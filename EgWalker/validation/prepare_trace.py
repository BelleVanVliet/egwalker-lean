
#!/usr/bin/env python3
"""Normalize editing traces into one-event-per-character Eg-walker operations.

Preserves transaction parent frontiers and never cuts a transaction in half.
"""

import argparse
import hashlib
import json
from pathlib import Path
import sys


def require_nat(x, context):
    if type(x) is not int or x < 0:
        raise ValueError(
            f"{context} must be a nonnegative integer; got {x!r}"
        )
    return x


def lean_char(char):
    if len(char) != 1:
        raise ValueError("one Unicode scalar value required")

    special = {
        "\\": "'\\\\'",
        "'": "'\\''",
        "\n": "'\\n'",
        "\r": "'\\r'",
        "\t": "'\\t'",
    }

    if char in special:
        return special[char]

    if ord(char) < 32 or ord(char) == 127:
        return f"'\\u{{{ord(char):x}}}'"

    return f"'{char}'"


def event_id(replica, seq):
    return {"replica": replica, "seq": seq}


def parse(data, max_events=None):
    if not isinstance(data, dict) or not isinstance(
        data.get("txns"), list
    ):
        raise ValueError("expected object containing txns array")

    if data.get("startContent", "") not in ("", None):
        raise ValueError(
            "nonempty startContent requires initialization support"
        )

    txns = data["txns"]
    agents = {}
    next_seq = {}
    tips = []
    events = []
    complete_txns = 0

    if max_events is not None:
        require_nat(max_events, "max_events")

    for i, txn in enumerate(txns):
        if max_events is not None and len(events) >= max_events:
            break

        if not isinstance(txn, dict):
            raise ValueError(f"txns[{i}] is not an object")

        parents = txn.get("parents")

        if not isinstance(parents, list):
            raise ValueError(
                f"txns[{i}] missing parents array; "
                "refusing to invent causality"
            )

        if not all(
            type(p) is int and 0 <= p < i for p in parents
        ):
            raise ValueError(
                f"txns[{i}] has invalid parent transaction index"
            )

        author = txn.get("agent")

        if not isinstance(author, (int, str)) or isinstance(
            author, bool
        ):
            raise ValueError(
                f"txns[{i}].agent must be string or integer"
            )

        patches = txn.get("patches")

        if not isinstance(patches, list) or not patches:
            raise ValueError(
                f"txns[{i}] needs nonempty patches array"
            )

        # Validate and count the ENTIRE transaction first.
        #
        # This is the important fix: do not add events or
        # allocate IDs until we know the entire transaction
        # fits within max_events.

        transaction_operations = []

        for j, patch in enumerate(patches):
            if not isinstance(patch, list) or len(patch) != 3:
                raise ValueError(
                    f"txns[{i}].patches[{j}] must be "
                    "[position, deletionCount, insertedText]"
                )

            pos = require_nat(
                patch[0], "patch position"
            )

            delete_count = require_nat(
                patch[1], "patch deletion count"
            )

            inserted = patch[2]

            if not isinstance(inserted, str):
                raise ValueError(
                    "inserted patch content must be a string"
                )

            if not delete_count and not inserted:
                raise ValueError(
                    "empty patch has no operations"
                )

            # Deletes occur at the same position.
            for _ in range(delete_count):
                transaction_operations.append(
                    ("delete", pos, None)
                )

            # Insert characters from left to right.
            for k, char in enumerate(inserted):
                transaction_operations.append(
                    ("insert", pos + k, char)
                )

        # Stop BEFORE the transaction if it would exceed
        # the event limit. Never emit a partial transaction.
        if (
            max_events is not None
            and len(events) + len(transaction_operations)
            > max_events
        ):
            break

        # Only now register the author and generate IDs.
        author_key = str(author)

        if author_key not in agents:
            agents[author_key] = len(agents) + 1

        replica = agents[author_key]

        # The first event depends on the transaction's parents.
        # Subsequent events depend on the previous event.
        chain = [tips[p] for p in parents]

        for op, index, char in transaction_operations:
            seq = next_seq.get(replica, 0)
            next_seq[replica] = seq + 1

            eid = event_id(replica, seq)

            event = {
                "id": eid,
                "parents": chain,
                "type": op,
                "position": index,
            }

            if char is not None:
                event["value"] = char

            events.append(event)
            chain = [eid]

        tips.append(chain[0])
        complete_txns += 1

    return {
        "format": "egwalker-lean-v1",
        "events": events,
        "agents": agents,
        "completedTransactions": complete_txns,
        "truncated": complete_txns != len(txns),
    }


def to_lean(norm):
    def id_expr(value):
        return "{ replica := %d, seq := %d }" % (
            value["replica"],
            value["seq"],
        )

    lines = [
        "import EgWalker.ReplayEngine",
        "open EgWalker",
        "",
        "/- Generated by validation/prepare_trace.py; "
        "do not hand-edit. -/",
        "def normalizedC2 : EventGraph := [",
    ]

    for index, event in enumerate(norm["events"]):
        parent_expr = ", ".join(
            id_expr(p) for p in event["parents"]
        )

        if event["type"] == "insert":
            op = (
                f'.insert {event["position"]} '
                f'{lean_char(event["value"])}'
            )
        else:
            op = f'.delete {event["position"]}'

        prefix = ", " if index else "  "

        lines.append(
            "  "
            + prefix
            + f'{{ id := {id_expr(event["id"])}, '
            + f'parents := [{parent_expr}], '
            + f'op := {op} }}'
        )

    lines.extend([
        "]",
        "",
        "def main : IO Unit := do",
        "  match replayEgWalker normalizedC2 with",
        '  | none => throw (IO.userError '
        '"Eg-walker replay rejected the normalized trace")',
        "  | some result => IO.print (String.ofList result)",
        "",
    ])

    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(
        description=__doc__
    )

    parser.add_argument(
        "input",
        type=Path,
    )

    parser.add_argument(
        "--max-events",
        type=int,
        default=None,
        help=(
            "Bound validation cost; "
            "stops at transaction boundaries"
        ),
    )

    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("validation/generated"),
    )

    args = parser.parse_args()

    try:
        raw = args.input.read_bytes()
        data = json.loads(raw)

        result = parse(
            data,
            args.max_events,
        )

        # A trace cannot be validated if no complete
        # transaction fits within the requested limit.
        if (
            args.max_events is not None
            and not result["events"]
        ):
            raise ValueError(
                "no complete transaction fits within "
                f"--max-events {args.max_events}; "
                "increase MAX_EVENTS or choose a larger limit"
            )

        args.out_dir.mkdir(
            parents=True,
            exist_ok=True,
        )

        normalized_path = (
            args.out_dir / "normalized.json"
        )

        normalized_path.write_text(
            json.dumps(
                result,
                indent=2,
                ensure_ascii=False,
            ) + "\n",
            encoding="utf-8",
        )

        lean_path = (
            args.out_dir / "C2ValidationMain.lean"
        )

        lean_path.write_text(
            to_lean(result),
            encoding="utf-8",
        )

        summary = {
            "source": str(args.input),
            "source_sha256": hashlib.sha256(
                raw
            ).hexdigest(),
            "transactions": result[
                "completedTransactions"
            ],
            "events": len(result["events"]),
            "truncated": result["truncated"],
            "agents": result["agents"],
        }

        report_path = (
            args.out_dir / "normalization_report.json"
        )

        report_path.write_text(
            json.dumps(
                summary,
                indent=2,
            ) + "\n",
            encoding="utf-8",
        )

        print(
            json.dumps(
                summary,
                indent=2,
            )
        )

    except (
        OSError,
        ValueError,
        json.JSONDecodeError,
    ) as exc:
        print(
            f"NORMALIZATION FAILED: {exc}",
            file=sys.stderr,
        )
        return 1

    return 0


if __name__ == "__main__":
    sys.exit(main())
