"""Anonymous presence slots, independent of permanent event identities."""
import time

ACTIVE_LIMIT = 60
LIFETIME_LIMIT = 4096
TIMEOUT = 8


def active(client, now):
    return bool(client['seen']) and now - client['seen'] < TIMEOUT


def acquire(clients, token):
    """Caller holds room lock. Preserve all IDs, sequence counters and retries."""
    now = time.monotonic()
    existing = clients.get(token)
    used = {c['guest'] for c in clients.values() if c is not existing and active(c, now)}
    if existing is not None and active(existing, now) and existing['guest'] not in used:
        return existing
    if len(used) >= ACTIVE_LIMIT:
        raise ValueError('Too many active collaborators; try again shortly.')
    slot = next(i for i in range(1, ACTIVE_LIMIT + 1) if i not in used)
    if existing is None:
        if len(clients) >= LIFETIME_LIMIT:
            raise ValueError('Demo visitor limit reached for this server session.')
        existing = {'id': len(clients) + 1, 'seq': 0, 'seen': 0}
        clients[token] = existing
    existing['guest'] = slot
    return existing


def participants(clients):
    now = time.monotonic()
    return sorted(({'id': c['id'], 'guest': c['guest'], 'name': f"Guest {c['guest']}"}
                   for c in clients.values() if active(c, now)), key=lambda c: c['guest'])
