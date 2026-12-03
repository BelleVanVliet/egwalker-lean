#!/usr/bin/env python3
"""Compare a full trace's original endContent with the reference output."""
import json
from pathlib import Path
import sys

def main():
    if len(sys.argv) != 3:
        print('Usage: check_expected.py TRACE_JSON REFERENCE_TEXT', file=sys.stderr)
        return 2
    trace = json.loads(Path(sys.argv[1]).read_text(encoding='utf-8'))
    expected = trace.get('endContent')
    if not isinstance(expected, str):
        print('No endContent in source trace; cannot check expected output', file=sys.stderr)
        return 2
    actual = Path(sys.argv[2]).read_text(encoding='utf-8')
    if actual != expected:
        print(f'FAIL source endContent differs from reference result; expected={len(expected)} codepoints, actual={len(actual)}', file=sys.stderr)
        return 1
    print(f'PASS reference output matches source endContent ({len(actual)} Unicode codepoints)')
    return 0

if __name__ == '__main__':
    sys.exit(main())
