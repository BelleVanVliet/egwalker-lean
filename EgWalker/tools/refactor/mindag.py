import sys,json,functools
deps={}
order=[]
for line in open(sys.argv[1]):
    m,_,rest=line.rstrip('\n').partition(' : '); m=m.strip()
    deps[m]=set(rest.split()) ; order.append(m)
UMB={'EgWalker','EgWalker.Proofs'}
new={}
@functools.lru_cache(None)
def clos(m):
    s=set()
    for i in new[m]: s|={i}|clos(i)
    return frozenset(s)
for m in order:   # header order is a topological order
    if m in UMB: continue
    d=deps[m]-UMB
    fwd=[x for x in d if x not in new]
    if fwd: sys.exit(f'forward reference: {m} -> {fwd} (analysis bug; refusing to write imports)')
    red={x for x in d if not any(x in clos(y) for y in d if y!=x)}
    new[m]=red
@functools.lru_cache(None)
def depth(m): return 1+max([depth(i) for i in new[m]] or [0])
json.dump({m:sorted(v) for m,v in new.items()},open(sys.argv[2],'w'),indent=1)
print('max depth',max(depth(m) for m in new))
for m in sorted(new,key=depth): print(depth(m),m.replace('EgWalker.',''),'<-',' '.join(x.replace('EgWalker.','') for x in sorted(new[m])))
