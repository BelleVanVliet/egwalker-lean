"""Move proof modules into conceptual subdirectories (git mv) and rewrite references.
usage (from the Lake project dir): python3 relayout.py layout.json [--dry]"""
import json, os, re, subprocess, sys
layout = json.load(open(sys.argv[1]))
dry = '--dry' in sys.argv
KEEP = {'Correctness', 'RegressionSmoke'}           # stay at EgWalker/Proofs/
group = {m: g for g, ms in layout.items() for m in ms}
names = [m for ms in layout.values() for m in ms]
assert len(names) == len(set(names)), 'module listed twice'
top = {f[:-5] for f in os.listdir('EgWalker/Proofs') if f.endswith('.lean')}
missing = top - set(group) - KEEP
extra = set(group) - top
assert not missing and not extra, (missing, extra)
for g in layout:
    assert g not in top, f'group dir {g} would clash with module {g}'

mod_re = re.compile(r'EgWalker\.Proofs\.(\w+)(?![\w])')
path_re = re.compile(r'Proofs/(\w+?)(?=(\*?\.lean|\*))')
def rewrite(text):
    text = mod_re.sub(lambda m: f'EgWalker.Proofs.{group[m[1]]}.{m[1]}' if m[1] in group else m[0], text)
    text = path_re.sub(lambda m: f'Proofs/{group[m[1]]}/{m[1]}' if m[1] in group else m[0], text)
    return text

if not dry:
    for g in layout: os.makedirs(f'EgWalker/Proofs/{g}', exist_ok=True)
    for m, g in group.items():
        subprocess.run(['git', 'mv', f'EgWalker/Proofs/{m}.lean', f'EgWalker/Proofs/{g}/{m}.lean'], check=True)

files = ['EgWalker.lean', 'Main.lean']
for root in ['EgWalker', 'validation']:
    for d, _, fs in os.walk(root):
        if 'generated' in d or 'third_party' in d: continue
        files += [os.path.join(d, f) for f in fs if f.endswith('.lean')]
changed = 0
for f in files:
    s = open(f).read(); t = rewrite(s)
    if s != t:
        changed += 1
        if not dry: open(f, 'w').write(t)
print(f'{len(group)} modules moved into {len(layout)} groups; {changed} Lean files rewritten')
