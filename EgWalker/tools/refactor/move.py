"""Move whole declarations between modules.
usage: move.py <root> <ranges.txt> <deps.txt(header order)> <explain.txt> <plan.json>
plan.json: {"Target.Module": {"doc": "...", "imports": [...], "decls": [names]}}
Cuts each decl's line range (incl. doc comment) from its source and appends it to the
target, ordered by original (module topological order, line). Adds `import Target` to
every module that referenced a moved decl (minimization happens afterwards)."""
import sys,json,re,os,collections
root,rng,depsf,exf,planf=sys.argv[1:6]
R={}
for l in open(rng):
    n,m,a,b=l.split(); R[n]=(m,int(a),int(b))
order={l.split(' : ')[0].strip():i for i,l in enumerate(open(depsf))}
users=collections.defaultdict(set); refs=collections.defaultdict(set)
for l in open(exf):
    mm=re.match(r'(\S+) (<-|==) (\S+) : (\S+) \(by (\S+)\)',l)
    if mm: users[mm[4]].add(mm[1]); refs[mm[5]].add(mm[4])
plan=json.load(open(planf))
path=lambda m: os.path.join(root,*m.split('.'))+'.lean'
moved={}  # decl -> target
for t,spec in plan.items():
    for d in spec['decls']: moved[d if d.startswith('_private') else 'EgWalker.'+d]=t
# sanity: a moved decl must not reference a private decl or a decl moved to a later target
torder=list(plan)
for d,t in moved.items():
    for r in refs[d]:
        if r.startswith('_private') and r not in moved: sys.exit(f'{d} uses private {r}')
        if r in moved and torder.index(moved[r])>torder.index(t): sys.exit(f'{d} ({t}) uses {r} ({moved[r]})')
# a private decl can move only together with every decl that references it
for x,rs in refs.items():
    for r in rs:
        if r.startswith('_private') and r in moved and moved.get(x)!=moved[r]:
            sys.exit(f'private {r} is used by {x}, which does not move with it')
cut=collections.defaultdict(list); texts=collections.defaultdict(list)
for d,t in moved.items():
    m,a,b=R[d]; cut[m].append((a,b,d))
for m,lst in cut.items():
    lines=open(path(m)).read().split('\n')
    for a,b,d in sorted(lst):
        texts[moved[d]].append((order[m],a,d,'\n'.join(lines[a-1:b])))
    keep=[True]*len(lines)
    for a,b,d in lst:
        for i in range(a-1,b): keep[i]=False
        # drop one following blank line
        if b<len(lines) and lines[b].strip()=='' : keep[b]=False
    open(path(m),'w').write('\n'.join(l for l,k in zip(lines,keep) if k))
for t,spec in plan.items():
    os.makedirs(os.path.dirname(path(t)),exist_ok=True)
    body='\n\n'.join(x[3] for x in sorted(texts[t]))
    if os.path.exists(path(t)):
        # append to an existing module, before its final `end EgWalker`,
        # optionally under a new section header
        old=open(path(t)).read(); i=old.rindex('end EgWalker')
        sec=''
        if spec.get('section'):
            extra=f"\n\n{spec['sectiondoc'].strip()}" if spec.get('sectiondoc') else ''
            sec=f"/-! ## {spec['section']}{extra} -/\n\n"
        for imp in spec.get('imports',[]):
            if f'import {imp}\n' not in old: old=f'import {imp}\n'+old; i=old.rindex('end EgWalker')
        open(path(t),'w').write(old[:i].rstrip('\n')+'\n\n'+sec+body+'\n\n'+old[i:])
    else:
        hdr=''.join(f'import {i}\n' for i in spec['imports'])
        open(path(t),'w').write(f"{hdr}\n/-!\n{spec['doc'].strip()}\n-/\n\nnamespace EgWalker\n\n{body}\n\nend EgWalker\n")
    for d in spec['decls']:
        key=d if d.startswith('_private') else 'EgWalker.'+d
        for u in users[key]:
            if u==t or u in plan or spec.get('noUserImports'): continue
            p=path(u); s=open(p).read()
            if f'import {t}\n' not in s:
                s=re.sub(r'(?m)^(import [^\n]*\n)', lambda mo: mo.group(1)+f'import {t}\n', s, count=1) if re.search(r'(?m)^import ',s) else f'import {t}\n'+s
                open(p,'w').write(s)
print({t:len(s['decls']) for t,s in plan.items()})
