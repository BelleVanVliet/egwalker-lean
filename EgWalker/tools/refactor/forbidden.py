"""Scan all tracked Lean files, with comments and string literals removed, for
proof shortcuts and unsafe constructs.
usage (from the Lake project dir): python3 tools/refactor/forbidden.py"""
import re, subprocess, sys
WORDS = ['sorry', 'admit', 'axiom', 'native_decide', 'ofReduceBool', 'decide!',
         'implemented_by', 'extern', 'unsafe', 'opaque', 'sorryAx']

def strip(src):
    out, i, depth = [], 0, 0
    while i < len(src):
        if src.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and src.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            i += 1; continue
        if src.startswith('--', i):
            j = src.find('\n', i); i = len(src) if j < 0 else j; continue
        if src[i] == '"':
            j = i + 1
            while j < len(src) and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            out.append('""'); i = j + 1; continue
        out.append(src[i]); i += 1
    return ''.join(out)

files = subprocess.run(['git', 'ls-files', '*.lean'], capture_output=True, text=True).stdout.split()
hits = 0
for f in files:
    code = strip(open(f).read())
    for w in WORDS:
        for m in re.finditer(r'(?<![\w.])' + re.escape(w) + r'(?![\w])', code):
            print(f'{f}: {w}'); hits += 1
print(f'{len(files)} Lean files scanned; hits: {hits}')
sys.exit(1 if hits else 0)
