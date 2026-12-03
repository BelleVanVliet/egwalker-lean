"""Check Markdown links and quoted source paths in the Lake project.
usage (from the Lake project dir): python3 tools/refactor/checklinks.py
Reports: relative links whose target does not exist, #anchors without a matching
heading, `Proofs/....lean` paths (in docs and Lean comments) that do not exist."""
import glob, os, re, subprocess, sys

tracked = subprocess.run(['git', 'ls-files', '.'], capture_output=True, text=True).stdout.split()
docs = [f for f in tracked if f.endswith('.md')]
leans = [f for f in tracked if f.endswith('.lean')]

def anchors(md):
    out = set()
    for h in re.findall(r'(?m)^#{1,6} (.*)$', open(md).read()):
        a = re.sub(r'[`*_~]', '', h).strip().lower()
        a = re.sub(r'[^\w\- ]', '', a).replace(' ', '-')
        out.add(a)
    return out

bad = 0
for d in docs:
    text = open(d).read()
    if d.endswith('PROOF_AUDIT.md'):
        text = text[:text.index('## Part II')]      # Part II is a historical log
    base = os.path.dirname(d)
    for target in re.findall(r'\]\(([^)\s]+)\)', text):
        if re.match(r'[a-z]+:', target):             # http:, https:, mailto:
            continue
        path, _, anchor = target.partition('#')
        full = os.path.normpath(os.path.join(base, path)) if path else d
        if path and not os.path.exists(full):
            print(f'{d}: missing link target {target}'); bad += 1
        elif anchor and full.endswith('.md') and anchor not in anchors(full):
            print(f'{d}: missing anchor {target}'); bad += 1
for f in docs + leans:
    text = open(f).read()
    if f.endswith('PROOF_AUDIT.md'):
        text = text[:text.index('## Part II')]
    if '/CLAUDE.md' in f or f == 'CLAUDE.md':
        continue                                      # historical notes quote old paths
    for p in re.findall(r'(?:EgWalker/)?(Proofs/[\w/]+\.lean)', text):
        if not os.path.exists('EgWalker/' + p):
            print(f'{f}: missing source path {p}'); bad += 1
print('problems:', bad)
sys.exit(1 if bad else 0)
