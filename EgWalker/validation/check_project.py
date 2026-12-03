#!/usr/bin/env python3
"""Offline structural checks. Not a replacement for the Lean compiler."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
modules = [root / 'EgWalker.lean', *sorted((root / 'EgWalker').rglob('*.lean')), root / 'Main.lean']
errors = []
for source in modules:
    content = source.read_text(encoding='utf-8')
    for imported in re.findall(r'^import\s+([\w.]+)\s*$', content, re.M):
        if imported.startswith('EgWalker'):
            target = root / (imported.replace('.', '/') + '.lean')
            if not target.is_file():
                errors.append(f'{source.relative_to(root)} imports missing {imported}')

main = (root / 'Main.lean').read_text(encoding='utf-8')
for case in ('sequentialExample', 'concurrentDeletionExample', 'doubleDeleteExample',
             'invalidIndexExample', 'missingParentExample', 'repeatedIdExample',
             'cyclicExample', 'concurrentExampleReversed',
             'concurrentDeletionExampleReversed'):
    if case not in main:
        errors.append(f'Main.lean does not exercise {case}')

if errors:
    print('\n'.join('FAIL ' + e for e in errors))
    sys.exit(1)
print(f'PASS all {len(modules)} Lean source files have resolvable local imports')
print('PASS main regression runner includes expected core scenarios')
print('NOTE Lean typechecking/execution has NOT been performed')
