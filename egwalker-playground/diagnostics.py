"""Bounded, anonymous, in-memory diagnostic journal for the public demo.
Not part of the verified merge implementation. No HTTP headers or tokens logged.
"""
from collections import deque
from functools import wraps
import json
import threading
import time
import traceback
from pathlib import Path
from datetime import datetime, timezone

_LOCK = threading.RLock()
_ROWS = deque()
_BYTES = 0
_DROPPED = 0
_SEQ = 0
MAX_BYTES = 2_000_000
MAX_ROWS = 2500
_LOCAL = threading.local()
_EXPORT_SLOT = threading.BoundedSemaphore(1)


def record(kind, action, **fields):
    global _BYTES, _DROPPED, _SEQ
    with _LOCK:
        _SEQ += 1
        row = dict(sequence=_SEQ, time=datetime.now(timezone.utc).isoformat(),
                   workspace=kind, action=action, **fields)
        raw = json.dumps(row, ensure_ascii=True, allow_nan=False, separators=(',', ':'))
        if len(raw) > MAX_BYTES:
            _DROPPED += 1
            return
        _ROWS.append(raw)
        _BYTES += len(raw)
        while len(_ROWS) > MAX_ROWS or _BYTES > MAX_BYTES:
            _BYTES -= len(_ROWS.popleft())
            _DROPPED += 1


def presence(kind, c):
    previous = c['seen']
    if not previous or time.monotonic() - previous >= 8:
        record(kind, 'presence', replica=c['id'], observed='active_after_absence')


def offline(kind, c):
    record(kind, 'offline', replica=c['id'])


def event_key(e):
    return (e['id']['replica'], e['id']['seq'])


def frontier(events):
    ids = {event_key(e) for e in events}
    for e in events:
        ids.difference_update((p['replica'], p['seq']) for p in e['parents'])
    return sorted(ids)


def replay(fn, events, phase, count=None, frontier=None):
    start = time.perf_counter()
    details = {'phase': phase,
               'event_count': len(events) if count is None else count,
               'frontier': globals()['frontier'](events) if frontier is None else list(frontier)}
    try:
        result = fn(events)
        details['ok'] = True
        details['result'] = result
        return result
    except Exception as exc:
        details.update(ok=False, error_type=type(exc).__name__)
        raise
    finally:
        details['elapsed_ms'] = round((time.perf_counter()-start)*1000, 3)
        if getattr(_LOCAL, 'calls', None) is not None:
            _LOCAL.calls.append(details)


def track_edit(kind):
    def decorate(fn):
        @wraps(fn)
        def wrapped(self, token, base, *args, **kwargs):
            previous = self.head
            start = time.perf_counter()
            calls = []
            prior_calls = getattr(_LOCAL, 'calls', None)
            _LOCAL.calls = calls
            result = None
            error = None
            error_site = None
            try:
                result = fn(self, token, base, *args, **kwargs)
                return result
            except Exception as exc:
                error = type(exc).__name__
                frame = traceback.extract_tb(exc.__traceback__)[-1]
                error_site = {"file": Path(frame.filename).name, "line": frame.lineno}
                raise
            finally:
                _LOCAL.calls = prior_calls
                if error is not None:
                    for call in calls:
                        call.pop("result", None)
                # Only numeric replica IDs; never store token, request ID,
                # raw request, invalid submitted content, or exception text.
                c = self.clients.get(token, {}) if isinstance(token, str) else {}
                record(kind, 'edit', replica=c.get('id'),
                       base=base if type(base) is int else None,
                       head_before=previous, head_after=self.head,
                       response_version=result.get('version') if result else None,
                       branch_version=result.get('branch_version') if result else None,
                       ok=error is None, error_type=error, error_site=error_site,
                       elapsed_ms=round((time.perf_counter()-start)*1000, 3),
                       replays=calls)
        return wrapped
    return decorate


def snapshot(room, kind):
    """Caller holds the corresponding room lock. Version frontiers uniquely
    identify their causal subsets of the exported full head event graph."""
    if room is None:
        return None
    versions = []
    for number, version in room.versions.items():
        known = getattr(version, 'frontier', None)  # text versions keep it
        item = {'version': number,
                'frontier': list(known) if known is not None else frontier(version.events),
                'event_count': version.count if known is not None else len(version.events)}
        if kind == 'text':
            item['text'] = version.text
        else:
            item['order'] = version.order
        versions.append(item)
    data = {'head_version': room.head, 'events': room.versions[room.head].events,
            'versions': versions}
    if kind == 'canvas':
        data['stroke_payloads'] = [dict(insertion_id=k, stroke=v)
                                   for k, v in sorted(room.payloads.items())]
    return data


def export(text_room, text_lock, canvas_room, canvas_lock):
    # Take both locks in a fixed order for a consistent cross-room snapshot.
    with text_lock, canvas_lock, _LOCK:
        data = {'format': 'egwalker-diagnostics-v1',
                'exported_at': datetime.now(timezone.utc).isoformat(),
                'text': snapshot(text_room, 'text'),
                'canvas': snapshot(canvas_room, 'canvas'),
                'journal': [json.loads(row) for row in _ROWS],
                'journal_rows_dropped': _DROPPED,
                'limitations': ['In-memory since server start; journal is bounded.',
                    'Only server-observed activity; unsent offline drafts and browser UI state are not captured.',
                    'Rejected input content and browser identity tokens are not collected; uncommitted event IDs may not be in the exported graph.',
                    'Replay timing is adapter wall time, not isolated Lean CPU time.']}
    return json.dumps(data, ensure_ascii=True, allow_nan=False, separators=(',', ':')).encode('utf-8')


def download(handler, text_room, text_lock, canvas_room, canvas_lock):
    if not _EXPORT_SLOT.acquire(blocking=False):
        return handler.respond(429, {'error': 'Diagnostic export busy; try again.'})
    try:
        payload = export(text_room, text_lock, canvas_room, canvas_lock)
        handler.send_response(200)
        handler.send_header('Content-Type', 'application/json; charset=utf-8')
        handler.send_header('Content-Disposition', 'attachment; filename="egwalker-diagnostics.json"')
        handler.send_header('Cache-Control', 'no-store')
        handler.send_header('X-Content-Type-Options', 'nosniff')
        handler.send_header('Content-Length', str(len(payload)))
        handler.end_headers()
        handler.wfile.write(payload)
    finally:
        _EXPORT_SLOT.release()
