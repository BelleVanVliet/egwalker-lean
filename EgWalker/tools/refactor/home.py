# For constants to move: transitive same-module closure, and the external modules they need.
import sys,re,collections,json,functools
new=json.load(open(sys.argv[1]))
ext=collections.defaultdict(set); intra=collections.defaultdict(set); modof={}
for l in open(sys.argv[2]):
    m=re.match(r'(\S+) (<-|==) (\S+) : (\S+) \(by (\S+)\)',l)
    if not m: continue
    A,k,B,c,u=m.groups(); modof[u]=A
    if k=='==': intra[u].add(c); modof[c]=A
    else: ext[u].add(B)
@functools.lru_cache(None)
def clos(m):
    s=set()
    for i in new[m]: s|={i}|clos(i)
    return frozenset(s)
sh=lambda x:x.replace('EgWalker.Proofs.','P.').replace('EgWalker.','')
for c in sys.argv[3:]:
    c='EgWalker.'+c
    todo=[c]; group=set()
    while todo:
        x=todo.pop()
        if x in group: continue
        group.add(x); todo+= [y for y in intra[x] if y not in group]
    needs=set().union(*[ext[x] for x in group])
    red={x for x in needs if not any(x in clos(y) for y in needs if y!=x)}
    print(f'{sh(c)} in {sh(modof.get(c,"?"))}: group={sorted(sh(x) for x in group)} needs={sorted(sh(x) for x in red)}')
