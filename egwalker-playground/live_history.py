"""Causal history visualization: schedule by the same ready-ID rule as Lean.
All displayed document contents come from the configured Lean executable.
This is prefix replay, not instrumentation of a single internal execution.
"""
import heapq


def key(e):
    i = e['id']
    return (i['replica'], i['seq'])


def parent_keys(e):
    return [(p['replica'], p['seq']) for p in e['parents']]


def schedule(events):
    by_id = {key(e): e for e in events}
    if len(by_id) != len(events):
        raise ValueError('Duplicate event identity')
    children = {k: [] for k in by_id}
    remaining = {}
    for k, e in by_id.items():
        parents = set(parent_keys(e))
        remaining[k] = len(parents)
        for p in parents:
            if p not in children:
                raise ValueError('Missing causal parent')
            children[p].append(k)
    ready = [k for k, count in remaining.items() if not count]
    heapq.heapify(ready)
    ordered = []
    while ready:
        k = heapq.heappop(ready)
        ordered.append(by_id[k])
        for child in children[k]:
            remaining[child] -= 1
            if not remaining[child]:
                heapq.heappush(ready, child)
    if len(ordered) != len(events):
        raise ValueError('Causal cycle')
    return ordered


def closure(roots, by_id):
    seen = set()
    stack = list(roots)
    while stack:
        k = stack.pop()
        if k not in seen:
            seen.add(k)
            stack.extend(parent_keys(by_id[k]))
    return seen


def label(k):
    return f'{k[0]}:{k[1]}'


def step_data(ordered, step, engine):
    if type(step) is not int or not 0 <= step <= len(ordered):
        raise ValueError('Invalid replay step')
    if step == 0:
        return {'step': 0, 'effect': '', 'prepare_before': '', 'prepare_after': '', 'event': None, 'retreat': [], 'advance': []}
    event = ordered[step - 1]
    by_id = {key(e): e for e in ordered}
    wanted = closure(parent_keys(event), by_id)
    old = closure([key(ordered[step - 2])], by_id) if step > 1 else set()
    prefix = ordered[:step]
    prepare = [e for e in prefix if key(e) in wanted]
    return {'step': step, 'event': event,
            'prepare_before': engine(prepare) if prepare else '',
            'prepare_after': engine(prepare + [event]),
            'effect': engine(prefix),
            'retreat': [label(key(e)) for e in reversed(prefix[:-1]) if key(e) in old - wanted],
            'advance': [label(key(e)) for e in prefix[:-1] if key(e) in wanted - old]}
