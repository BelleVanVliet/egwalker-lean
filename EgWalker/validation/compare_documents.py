#!/usr/bin/env python3
"""Compare final visible documents produced from the SAME editing history.

Usage:
  python3 validation/compare_documents.py reference.txt lean.txt

Inputs are raw UTF-8 text outputs, without log lines or debug headers.
Exits nonzero for differences, undecodable UTF-8, or missing files.
"""
import hashlib
import pathlib
import sys


def main() -> int:
    if len(sys.argv) != 3:
        print('Usage: compare_documents.py REFERENCE_TEXT LEAN_TEXT', file=sys.stderr)
        return 2
    paths = [pathlib.Path(p) for p in sys.argv[1:]]
    try:
        contents = [p.read_bytes() for p in paths]
        texts = [b.decode('utf-8') for b in contents]
    except (OSError, UnicodeDecodeError) as exc:
        print(f'Cannot compare files: {exc}', file=sys.stderr)
        return 2
    for path, data, text in zip(paths, contents, texts):
        print(f'{path}: {len(data)} bytes, {len(text)} Unicode code points, sha256={hashlib.sha256(data).hexdigest()}')
    if contents[0] == contents[1]:
        print('MATCH: documents are byte-for-byte identical')
        return 0
    pos = next((i for i, (a, b) in enumerate(zip(texts[0], texts[1])) if a != b), min(map(len, texts)))
    print(f'MISMATCH: first differing Unicode code-point offset: {pos}')
    for label, text in zip(('Reference', 'Lean'), texts):
        print(f'{label} around mismatch: {text[max(0, pos - 24):pos + 24]!r}')
    return 1


if __name__ == '__main__':
    sys.exit(main())
