import re,glob
for f in sorted(glob.glob('EgWalker/Proofs/**/*.lean',recursive=True)):
    lines=open(f).read().split('\n'); i=0
    while i<len(lines):
        if lines[i].startswith('/-! ##'):
            j=i
            while '-/' not in lines[j]: j+=1
            k=j+1
            while k<len(lines) and lines[k].strip()=='': k+=1
            if k>=len(lines) or lines[k].startswith('/-!') or lines[k].startswith('end EgWalker') or lines[k]=='end':
                print('EMPTY',f,i+1,lines[i][:60])
            i=j
        i+=1
