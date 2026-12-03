#!/usr/bin/env python3
"""Fast source-only checks, NOT a Lean kernel verification."""
from pathlib import Path
import collections
import json
import re
import sys

root = Path(__file__).resolve().parents[1]
manifest = json.loads((root / 'REFACTOR_MANIFEST.json').read_text())
sources = [root / 'EgWalker.lean', root / 'Main.lean', *sorted((root / 'EgWalker').rglob('*.lean'))]
modules = {'.'.join(p.relative_to(root).with_suffix('').parts): p for p in sources}
imports = {m: re.findall(r'(?m)^\s*import\s+(\S+)', p.read_text()) for m, p in modules.items()}
errors = []
for name, children in imports.items():
    for child in children:
        if child not in modules:
            errors.append(f'{name} imports nonexistent {child}')
state = {}
def visit(node):
    if state.get(node) == 1:
        errors.append(f'cycle involving {node}')
        return
    if state.get(node) == 2:
        return
    state[node] = 1
    for n in imports[node]:
        if n in imports:
            visit(n)
    state[node] = 2
for mod in imports:
    visit(mod)
proofs = sorted((root / 'EgWalker' / 'Proofs').rglob('*.lean'))
if len(proofs) < manifest['newProofCount']:
    errors.append('proof module count unexpectedly fell below original refactor baseline')
statements = [re.findall(r'(?m)^\s*(?:sorry\b|admit\b|axiom\s+[\w«])', p.read_text()) for p in sources]
# The inherited main-theorem `sorry` and the `opaque egWalkerReplay` placeholder
# were removed when the main theorem was proved; now require none at all.
if sum(map(len, statements)) != 0:
    errors.append('found sorry/admit/axiom statements: ' + repr([x for g in statements for x in g]))
if 'def egWalkerReplay : EventGraph → TaggedDocument := egWalkerReplayTotal' not in \
        (root/'EgWalker'/'Proofs'/'Correctness.lean').read_text():
    errors.append('main theorem no longer refers to the executable egWalkerReplayTotal')
if errors:
    for issue in errors:
        print('FAIL:', issue, file=sys.stderr)
    sys.exit(1)
print(f'PASS: {len(modules)} local modules; acyclic imports; {len(proofs)} proof modules')
print('PASS: no sorry/admit/axiom statements; egWalkerReplay := egWalkerReplayTotal')
print('NOTE: these are source-only checks, not Lean type checking')
