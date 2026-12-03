"""Educational, unoptimized Eg-walker-style event-graph replay.

Uses causal prepare/effect views and a deterministic replay sequence policy.
Not an implementation of the paper's optimized Yjs/YATA ordering or B-trees.
"""
from dataclasses import dataclass, field
from typing import Optional

EventId = tuple[str, int]


@dataclass(frozen=True)
class Event:
    id: EventId
    parents: tuple[EventId, ...]
    kind: str  # 'insert' or 'delete'
    pos: int
    char: str = ''

    def json(self):
        return {"id": f"{self.id[0]}:{self.id[1]}", "parents": [f"{r}:{n}" for r, n in self.parents],
                "kind": self.kind, "pos": self.pos, "char": self.char}


@dataclass
class Record:
    id: EventId
    char: str
    left: Optional[EventId]
    deleted_by: set[EventId] = field(default_factory=set)


def ordered_events(events: dict[EventId, Event]) -> list[Event]:
    """Canonical topological order; rejects cycles and missing parents."""
    done = set()
    result = []
    while len(done) < len(events):
        available = [ev for ev in events.values() if ev.id not in done and all(p in done for p in ev.parents)]
        if not available:
            raise ValueError("Invalid event graph: missing parent or cycle")
        ev = min(available, key=lambda x: x.id)
        done.add(ev.id)
        result.append(ev)
    return result


def ancestors(event_ids: set[EventId], events: dict[EventId, Event]) -> set[EventId]:
    out = set()
    stack = list(event_ids)
    while stack:
        eid = stack.pop()
        if eid in out:
            continue
        if eid not in events:
            raise ValueError(f"Missing ancestor {eid}")
        out.add(eid)
        stack.extend(events[eid].parents)
    return out


def linearize(records: dict[EventId, Record]) -> list[Record]:
    children: dict[Optional[EventId], list[Record]] = {}
    for rec in records.values():
        children.setdefault(rec.left, []).append(rec)
    # RGA insertion: insert newer/high-ID siblings immediately after anchor.
    for siblings in children.values():
        siblings.sort(key=lambda r: r.id, reverse=True)
    out = []
    def visit(left):
        for rec in children.get(left, []):
            out.append(rec)
            visit(rec.id)
    visit(None)
    if len(out) != len(records):
        raise ValueError("Invalid insertion anchor graph")
    return out


def replay(events: dict[EventId, Event], with_trace: bool = True) -> dict:
    """Walk the event DAG, adjusting the prepare version to each event's parents.

    Effect state accumulates all processed edits. Prepare state is the causal
    past of the event about to be applied. Logical deletes are kept as records.
    """
    records: dict[EventId, Record] = {}
    sequence: list[Record] = []
    event_targets: dict[EventId, EventId] = {}
    processed: set[EventId] = set()
    prepare: set[EventId] = set()
    trace = []
    ordered = ordered_events(events)
    for ev in ordered:
        wanted = ancestors(set(ev.parents), events)
        retreat = sorted(prepare - wanted, reverse=True)
        advance = sorted(wanted - prepare)
        prepare = wanted
        seq = sequence
        visible_prepare = [r for r in seq if r.id in prepare and not (r.deleted_by & prepare)]
        if ev.kind == 'insert':
            if not (0 <= ev.pos <= len(visible_prepare)) or len(ev.char) != 1:
                raise ValueError(f"Invalid insertion position for {ev.id}")
            left = visible_prepare[ev.pos - 1].id if ev.pos else None
            rec = Record(id=ev.id, char=ev.char, left=left)
            records[ev.id] = rec
            # Insert immediately before the next prepare-visible character.
            # Concurrent effect-only records stay in their established order.
            # This is a simplified deterministic sequence policy, not YATA.
            right = visible_prepare[ev.pos].id if ev.pos < len(visible_prepare) else None
            index = next((i for i, existing in enumerate(sequence) if existing.id == right), len(sequence))
            sequence.insert(index, rec)
            event_targets[ev.id] = ev.id
        elif ev.kind == 'delete':
            if not (0 <= ev.pos < len(visible_prepare)):
                raise ValueError(f"Invalid deletion position for {ev.id}")
            target = visible_prepare[ev.pos].id
            records[target].deleted_by.add(ev.id)
            event_targets[ev.id] = target
        else:
            raise ValueError(f"Unknown event kind: {ev.kind}")
        processed.add(ev.id)
        prepare = wanted | {ev.id}
        effect = [r for r in sequence if not r.deleted_by]
        if with_trace:
            trace.append({"event": ev.json(), "retreat": [f"{r}:{n}" for r, n in retreat],
                          "advance": [f"{r}:{n}" for r, n in advance],
                          "target": ':'.join(map(str, event_targets[ev.id])),
                          "effect": ''.join(r.char for r in effect),
                          "prepare_count": len(wanted)})
    seq = sequence
    return {"text": ''.join(r.char for r in seq if not r.deleted_by),
            "trace": trace, "records": [{"id": f"{r.id[0]}:{r.id[1]}", "char": r.char,
                                        "left": f"{r.left[0]}:{r.left[1]}" if r.left else None,
                                        "visible": not r.deleted_by,
                                        "deleted_by": [f"{x[0]}:{x[1]}" for x in sorted(r.deleted_by)]}
                                       for r in seq]}
