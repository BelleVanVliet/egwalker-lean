# For each import edge A <- B, the constants of B used by A; compute the transitive same-module group
# of those constants and the depth at which the group could live. Report edges where it could sink >= 3.
import sys,re,json,collections,functools
cur=json.load(open(sys.argv[1]))
ext=collections.defaultdict(set); intra=collections.defaultdict(set); modof={}; used=collections.defaultdict(set)
for l in open(sys.argv[2]):
    m=re.match(r'(\S+) (<-|==) (\S+) : (\S+) \(by (\S+)\)',l)
    if not m: continue
    A,k,B,c,u=m.groups(); modof[u]=A
    if k=='==': intra[u].add(c)
    else: ext[u].add(B); used[(A,B)].add(c)
@functools.lru_cache(None)
def depth(m): return 1+max([depth(i) for i in cur.get(m,[])] or [0])
def group(c):
    todo=[c]; g=set()
    while todo:
        x=todo.pop()
        if x in g: continue
        g.add(x); todo+=list(intra[x])
    return g
sh=lambda x:x.replace('EgWalker.Proofs.','').replace('EgWalker.','')
rows=[]
for A,imps in cur.items():
    for B in imps:
        cs=used[(A,B)]
        if not cs: continue
        g=set().union(*[group(c) for c in cs])
        needs=set().union(*[ext[x] for x in g])
        h=max([depth(n) for n in needs] or [0])+1
        if depth(B)-h>=3: rows.append((depth(A),sh(A),sh(B),depth(B),h,len(g),sorted(sh(x) for x in cs)[:4],sorted(sh(x) for x in needs)))
for r in sorted(rows,reverse=True): print(r[0],r[1],'<-',r[2],f'(B depth {r[3]}, could live at {r[4]}, group {r[5]})',r[6],'needs',r[7])
