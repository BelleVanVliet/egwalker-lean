import json,re,sys,os
root=sys.argv[1]; new=json.load(open(sys.argv[2]))
for m,imps in new.items():
    p=os.path.join(root,*m.split('.'))+'.lean'
    src=open(p).read().split('\n')
    idx=[i for i,l in enumerate(src) if re.match(r'^import\s+EgWalker',l)]
    if not idx and not imps: continue
    assert idx and idx==list(range(idx[0],idx[-1]+1)), (m,idx)
    out=src[:idx[0]]+['import '+x for x in imps]+src[idx[-1]+1:]
    if not imps and idx[0]==0 and len(out)>0 and out[0]=='' : out=out[1:]
    open(p,'w').write('\n'.join(out))
print('rewrote',len(new))
