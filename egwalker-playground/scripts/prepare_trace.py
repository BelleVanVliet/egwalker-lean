#!/usr/bin/env python3
"""Normalize the paper's transaction editing trace into one-event-per-character Eg-walker operations.

Unlike a flat text replay, this conversion preserves transaction parent frontiers.
It never invents missing causal parents or silently alters Unicode positions.

Example:
 python3 validation/prepare_trace.py validation/data/C2.json --max-events 200
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys


def require_nat(x, context):
    if type(x) is not int or x < 0:
        raise ValueError(f'{context} must be a nonnegative integer; got {x!r}')
    return x


def lean_char(char):
    if len(char) != 1:
        raise ValueError('one Unicode scalar value required')
    # Lean's character literal recognizes Unicode escapes; avoid multiline control chars.
    special = {'\\': "'\\\\'", "'": "'\\\''", '\n': "'\\n'", '\r': "'\\r'", '\t': "'\\t'"}
    if char in special:
        return special[char]
    if ord(char) < 32 or ord(char) == 127:
        return f"'\\u{{{ord(char):x}}}'"
    return f"'{char}'"


def event_id(replica, seq):
    return {'replica': replica, 'seq': seq}


def parse(data, max_events=None, allow_partial_transaction=False):
    if not isinstance(data, dict) or not isinstance(data.get('txns'), list):
        raise ValueError('expected object containing txns array')
    if data.get('startContent', '') not in ('', None):
        raise ValueError('nonempty startContent requires initialization support')
    txns = data['txns']
    agents = {}
    next_seq = {}
    tips = []
    events = []
    complete_txns = 0
    partial_transaction = False

    if max_events is not None:
        require_nat(max_events, 'max_events')

    for i, txn in enumerate(txns):
        if max_events is not None and len(events) >= max_events:
            break
        if not isinstance(txn, dict):
            raise ValueError(f'txns[{i}] is not an object')
        # Parent references are transaction indices. All parents must already
        # have been converted, so each parent tip is known.
        parents = txn.get('parents')
        if not isinstance(parents, list):
            raise ValueError(f'txns[{i}] missing parents array; refusing to invent causality')
        if not all(type(p) is int and 0 <= p < i for p in parents):
            raise ValueError(f'txns[{i}] has invalid parent transaction index')
        author = txn.get('agent')
        if not isinstance(author, (int, str)) or isinstance(author, bool):
            raise ValueError(f'txns[{i}].agent must be string or integer')
        patches = txn.get('patches')
        if not isinstance(patches, list) or not patches:
            raise ValueError(f'txns[{i}] needs nonempty patches array')

        # Count the full transaction without allocating its potentially enormous
        # list of character events (S1 begins with >779,000 operations).
        total_operations = 0
        for j, patch in enumerate(patches):
            if not isinstance(patch, list) or len(patch) != 3:
                raise ValueError(f'txns[{i}].patches[{j}] must be [position, deletionCount, insertedText]')
            require_nat(patch[0], 'patch position')
            delete_count = require_nat(patch[1], 'patch deletion count')
            inserted = patch[2]
            if not isinstance(inserted, str):
                raise ValueError('inserted patch content must be a string')
            if not delete_count and not inserted:
                raise ValueError('empty patch has no operations')
            total_operations += delete_count + len(inserted)

        remaining = None if max_events is None else max_events - len(events)
        if remaining is not None and total_operations > remaining:
            if not allow_partial_transaction:
                break
            partial_transaction = True
            take = remaining
        else:
            take = total_operations

        # A selected prefix is a causally ordered sequence of char events.
        # Parent frontiers still refer only to earlier completed transactions.
        # Within the current transaction, every operation depends on the prior
        # one. This mode is explicitly NOT a complete-transaction replay.
        def selected_operations():
            count = 0
            for pos, delete_count, inserted in patches:
                for _ in range(delete_count):
                    if count >= take:
                        return
                    yield ('delete', pos, None)
                    count += 1
                for offset, char in enumerate(inserted):
                    if count >= take:
                        return
                    yield ('insert', pos + offset, char)
                    count += 1

        author_key = str(author)
        if author_key not in agents:
            agents[author_key] = len(agents) + 1
        replica = agents[author_key]
        chain = [tips[p] for p in parents]
        for op, index, char in selected_operations():
            seq = next_seq.get(replica, 0)
            next_seq[replica] = seq + 1
            eid = event_id(replica, seq)
            events.append({'id': eid, 'parents': chain, 'type': op,
                           'position': index, **({'value': char} if char is not None else {})})
            chain = [eid]

        if partial_transaction:
            break  # Do not register a partially completed transaction as a tip.
        tips.append(chain[0])
        complete_txns += 1
    return {'format': 'egwalker-lean-v1', 'events': events, 'agents': agents,
            'completedTransactions': complete_txns, 'truncated': complete_txns != len(txns),
            'partialTransaction': partial_transaction}


def to_lean(norm):
    def id_expr(value):
        return '{ replica := %d, seq := %d }' % (value['replica'], value['seq'])
    lines = [
        'import EgWalker.ReplayEngine',
        'open EgWalker',
        '',
        '/- Generated by validation/prepare_trace.py; do not hand-edit. -/',
        'def normalizedC2 : EventGraph := [',
    ]
    for index, event in enumerate(norm['events']):
        parent_expr = ', '.join(id_expr(p) for p in event['parents'])
        op = (f'.insert {event["position"]} {lean_char(event["value"])}' if
              event['type'] == 'insert' else f'.delete {event["position"]}')
        lines.append('  ' + (', ' if index else '  ') +
                     f'{{ id := {id_expr(event["id"])}, parents := [{parent_expr}], op := {op} }}')
    lines.extend([
        ']', '',
        'def main : IO Unit := do',
        '  match replayEgWalker normalizedC2 with',
        '  | none => throw (IO.userError "Eg-walker replay rejected the normalized trace")',
        '  | some result => IO.print (String.ofList result)',
        '',
    ])
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('--max-events', type=int, default=None,
                        help='Bound validation cost; stops at transaction boundaries')
    parser.add_argument('--allow-partial-transaction', action='store_true',
                        help='Use a causally ordered event prefix within a large transaction')
    parser.add_argument('--out-dir', type=Path, default=Path('validation/generated'))
    args = parser.parse_args()
    try:
        raw = args.input.read_bytes()
        data = json.loads(raw)
        result = parse(data, args.max_events, args.allow_partial_transaction)
        if args.max_events is not None and not result['events']:
            raise ValueError(
                f'no complete transaction fits within --max-events {args.max_events}; '
                'increase MAX_EVENTS or choose a larger limit'
            )
        args.out_dir.mkdir(parents=True, exist_ok=True)
        (args.out_dir / 'normalized.json').write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
        (args.out_dir / 'C2ValidationMain.lean').write_text(to_lean(result), encoding='utf-8')
        summary = {'source': str(args.input), 'source_sha256': hashlib.sha256(raw).hexdigest(),
                   'transactions': result['completedTransactions'], 'events': len(result['events']),
                   'truncated': result['truncated'], 'partialTransaction': result['partialTransaction'],
                   'agents': result['agents']}
        (args.out_dir / 'normalization_report.json').write_text(json.dumps(summary, indent=2) + '\n', encoding='utf-8')
        print(json.dumps(summary, indent=2))
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        print(f'NORMALIZATION FAILED: {exc}', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
