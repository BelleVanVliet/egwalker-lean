"""Split a concatenated proof module at section boundaries (line based, so every
comment between declarations is kept).

usage (from the Lake project dir): split.py <plan.json>
plan.json: {"source": "EgWalker/Proofs/Causal/Scheduling.lean",
            "parts": [{"module": "EgWalker.Proofs.Causal.ReplayWitness",
                       "from": 15, "to": 551}, ...]}
Each part is a contiguous line range of the source (1-based, inclusive) that
starts with a `/-! # Title ... -/` comment; that comment becomes the new
module's documentation. The new module imports the source's imports and every
earlier part (`mindag.py` minimizes the imports afterwards). The lines of all
parts are removed from the source, which imports the last part. A part with
`"after": true` instead imports the (reduced) source; every module that
imported the source then also imports all new parts, until `mindag.py`
computes the real imports."""
import json, os, re, sys

plan = json.load(open(sys.argv[1]))
src = plan['source']
lines = open(src).read().split('\n')
imports = [l for l in lines if re.match(r'^import\s', l)]
path = lambda m: os.path.join(*m.split('.')) + '.lean'
prev = []
after = []
cut = set()
srcmod = '.'.join(src[:-5].split('/'))
for part in plan['parts']:
    a, b = part['from'], part['to']
    body = lines[a - 1:b]
    cut.update(range(a - 1, b))
    # the leading /-! ... -/ comment is the module doc
    text = '\n'.join(body)
    m = re.match(r'\s*(/-!.*?-/)', text, flags=re.S)
    assert m, f'part {part["module"]} does not start with a /-! comment'
    doc = m.group(1)
    rest = text[m.end():].strip('\n')
    if part.get('after'):
        hdr = f'import {srcmod}'
    else:
        hdr = '\n'.join(imports + [f'import {p}' for p in prev])
    out = f'{hdr}\n\n{doc}\n\nnamespace EgWalker\n\n{rest}\n\nend EgWalker\n'
    os.makedirs(os.path.dirname(path(part['module'])), exist_ok=True)
    open(path(part['module']), 'w').write(out)
    (after if part.get('after') else prev).append(part['module'])
kept = [l for i, l in enumerate(lines) if i not in cut]
kept = [l for l in kept if not re.match(r'^import\s', l)]
while kept and kept[0].strip() == '':
    kept.pop(0)
hdr = '\n'.join(imports + ([f'import {prev[-1]}'] if prev else []))
open(src, 'w').write(hdr + '\n\n' + '\n'.join(kept))
if after:
    for root, _, fs in os.walk('EgWalker'):
        for f in fs:
            q = os.path.join(root, f)
            if not f.endswith('.lean') or q == src or any(q == path(m) for m in after):
                continue
            t = open(q).read()
            if re.search(rf'(?m)^import {re.escape(srcmod)}$', t):
                t = re.sub(rf'(?m)^import {re.escape(srcmod)}$',
                           f'import {srcmod}\n' + '\n'.join(f'import {m}' for m in after), t, count=1)
                open(q, 'w').write(t)
print('wrote', len(prev) + len(after), 'modules;', len(cut), 'lines moved')
