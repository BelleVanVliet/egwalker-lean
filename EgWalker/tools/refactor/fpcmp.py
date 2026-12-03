import sys
def load(p): return {l.split('\t')[0]:l.rstrip('\n').split('\t')[1:] for l in open(p)}
a,b=load(sys.argv[1]),load(sys.argv[2])
print('decls',len(a),'->',len(b))
print('removed',sorted(set(a)-set(b))); print('added',sorted(set(b)-set(a)))
moves=0; bad=[]
for n in set(a)&set(b):
    ka,ma,ta,va=a[n]; kb,mb,tb,vb=b[n]
    if (ka,ta,va)!=(kb,tb,vb): bad.append(n)
    elif ma!=mb: moves+=1
print('kind/type/value changed:',bad); print('moved between modules:',moves)
