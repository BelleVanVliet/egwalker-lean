"""Rewrite `Proofs/<Module>` references in Markdown docs to the conceptual layout.
usage (from the Lake project dir): python3 tools/refactor/docpaths.py tools/refactor/layout.json FILE...
In PROOF_AUDIT.md only Part I is rewritten; Part II is a historical log."""
import json, re, sys
layout = json.load(open(sys.argv[1]))
group = {m: g for g, ms in layout.items() for m in ms}
pat = re.compile(r'Proofs/(\w+)(?![\w/])')
def fix(t):
    return pat.sub(lambda m: f'Proofs/{group[m[1]]}/{m[1]}' if m[1] in group else m[0], t)
for f in sys.argv[2:]:
    s = open(f).read()
    if f.endswith('PROOF_AUDIT.md'):
        i = s.index('## Part II')
        new = fix(s[:i]) + s[i:]
    else:
        new = fix(s)
    if new != s:
        open(f, 'w').write(new)
        print(f, sum(1 for _ in pat.finditer(s)), 'references checked')
