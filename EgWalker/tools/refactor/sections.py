"""Regroup a file consisting of header + `namespace EgWalker` + decl blocks + `end EgWalker`
into titled sections, keeping every block after the blocks it references."""
import sys,re,json
path,specf=sys.argv[1],sys.argv[2]
spec=json.load(open(specf))   # [[title, [names]], ...]
s=open(path).read()
head,rest=s.split('namespace EgWalker\n',1)
body,tail=rest.rsplit('end EgWalker',1)
blocks=[b.strip('\n') for b in re.split(r'\n\n(?=(?:/--|theorem |private theorem |def ))',body.strip('\n'))]
name=lambda b: re.search(r'(?m)^(?:private )?(?:theorem|def) (\S+)',b).group(1)
B={name(b):b for b in blocks}
assert len(B)==len(blocks)
sec={n:i for i,(t,ns) in enumerate(spec) for n in ns}
missing=set(B)-set(sec); assert not missing, missing
deps={n:{m for m in B if m!=n and re.search(r'(?<![\w.\'?])'+re.escape(m)+r'(?![\w\'?])',B[n])} for n in B}
want=[n for t,ns in spec for n in ns]
done=[];placed=set()
def place(n,stack=()):
    if n in placed: return
    assert n not in stack, ('cycle',n)
    for d in sorted(deps[n],key=want.index): place(d,stack+(n,))
    placed.add(n); done.append(n)
for n in want: place(n)
out=[];cur=None
for n in done:
    if sec[n]!=cur:
        cur=sec[n]; out.append(f'/-! ## {spec[cur][0]} -/')
    out.append(B[n])
moved=[n for n in done if done.index(n)!=want.index(n)]
open(path,'w').write(head+'namespace EgWalker\n\n'+'\n\n'.join(out)+'\n\nend EgWalker'+tail)
print('blocks',len(done),'reordered for deps:',[n for i,n in enumerate(done) if n!=want[i]][:8])
