"""Strict statement-preservation check between two fingerprint files
(`DepAnalysis.lean fingerprint`).

usage: fpdiff.py <baseline.tsv> <new.tsv> [protected.txt] [--removed removed.tsv] [-v]

Accepted differences:
  * new declarations (reported);
  * a declaration moved to another module (the module is ignored);
  * changed *proofs* of theorems (theorem values are not fingerprinted).
  * a missing baseline declaration listed in `removed.tsv` (an internal lemma
    deliberately removed, with its replacement; reported);
Rejected (exit 1):
  * any other missing baseline declaration;
  * a declaration whose kind or type changed;
  * a definition / opaque whose body changed (executable or specification change).
`protected.txt` (optional, one name per line, e.g. the theorems of
validation/AxiomCheck.lean) is checked to be present with an identical type.
Lean-realized auxiliaries (private matcher equations / splitters) and the
notation machinery of `local notation` are ignored, as in fpcheck.py."""
import sys, re, collections

AUX = re.compile(r'^_private\..*\.(match_\d+(\.(eq_\d+|splitter|congr_eq_\d+))?)$')
NOTATION = re.compile(r'(^_private\.EgWalker\._aux_)|(^_private\.EgWalker\.term\w+_$)')


def load(path):
    decls = {}
    for line in open(path):
        n, k, m, t, v = line.rstrip('\n').split('\t')
        if AUX.match(n) or NOTATION.search(n):
            continue
        decls[n] = (k, t, v, m)
    return decls


args = [a for a in sys.argv[1:] if a != '-v']
removed = {}
if '--removed' in args:
    i = args.index('--removed')
    for l in open(args[i + 1]):
        if l.strip() and not l.startswith('#'):
            n, why = l.rstrip('\n').split('\t', 1)
            removed[n] = why
    del args[i:i + 2]
base, new = load(args[0]), load(args[1])
prot = []
if len(args) > 2:
    prot = [l.strip() for l in open(args[2]) if l.strip()]

missing_all = sorted(n for n in base if n not in new)
allowed = [n for n in missing_all if n in removed]
missing = [n for n in missing_all if n not in removed]
stale = sorted(n for n in removed if n in new or n not in base)
kind_or_type = sorted(n for n in base if n in new and base[n][:2] != new[n][:2])
body = sorted(n for n in base if n in new and base[n][0] in ('def', 'opaque')
              and base[n][2] != new[n][2])
added = sorted(n for n in new if n not in base)
moved = sorted(n for n in base if n in new and base[n][3] != new[n][3])

print(f'baseline declarations: {len(base)}; new: {len(new)}')
print(f'missing: {len(missing)}; kind/type changed: {len(kind_or_type)}; '
      f'definition body changed: {len(body)}')
print(f'moved to another module: {len(moved)}; added: {len(added)}; '
      f'intentionally removed (listed): {len(allowed)}')
for n in allowed:
    print(f'  removed: {n} -> {removed[n]}')
for n in stale:
    print(f'  NOTE: listed as removed but present or not in baseline: {n}')
for label, xs in (('MISSING', missing), ('TYPE CHANGED', kind_or_type), ('BODY CHANGED', body)):
    for n in xs:
        print(f'  {label}: {n}')
pmiss = [p for p in prot if ('EgWalker.' + p) not in new or base.get('EgWalker.' + p, (None, None))[:2]
         != new['EgWalker.' + p][:2]]
if prot:
    print(f'protected theorems: {len(prot)}; identical statements: {len(prot) - len(pmiss)}')
    for p in pmiss:
        print(f'  PROTECTED CHANGED OR MISSING: {p}')
if '-v' in sys.argv:
    for n in added:
        print(f'  added: {n} ({new[n][0]}, {new[n][3]})')
    for n in moved:
        print(f'  moved: {n}: {base[n][3]} -> {new[n][3]}')
ok = not (missing or kind_or_type or body or pmiss or [p for p in prot if 'EgWalker.' + p in removed])
print('RESULT:', 'OK (statements and definitions preserved)' if ok else 'FAIL')
sys.exit(0 if ok else 1)
