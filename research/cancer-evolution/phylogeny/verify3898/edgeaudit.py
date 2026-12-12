from collections import Counter
import json
from pathlib import Path
from alledits import topologies

def paths(tree,n):
    masks=[0]*n
    owner=iter(1<<j for j in range(2*n))
    def visit(t,path):
        if isinstance(t,int):
            masks[t]=path
        else:
            for z in t:visit(z,path|next(owner))
    visit(tree,0)
    return masks

def fromparent(par,n):
    masks=[0]*len(par)
    for i in reversed(range(len(par)-1)):
        masks[i]=masks[par[i]]|(1<<i)
    return masks[:n]

def hull(v):
    u=-1
    w=0
    for p in v:
        u &= p
        w |= p
    return w & ~u

def good(masks):
    seen=0
    for h in masks:
        if seen&h:return False
        seen|=h
    return True

def repairs(c,masks):
    groups=[[i for i,z in enumerate(c) if z==s] for s in range(1,7)]
    edges=[hull(masks[i] for i in g) for g in groups]
    assert not good(edges)
    for a,g in enumerate(groups):
        if len(g)==1:continue
        other=edges[:a]+edges[a+1:]
        if not good(other):continue
        for i in g:
            left=hull(masks[t] for t in g if t!=i)
            if not good(other+[left]):continue
            for b,d in enumerate(groups):
                if a==b:continue
                h=hull(masks[t] for t in d+[i])
                if good([left,h]+[z for k,z in enumerate(edges) if k not in (a,b)]):
                    yield i,b+1
def slots(i,n):
    j,r=divmod(i,3)
    if r==0:return [2*j,2*j+1]
    if r==1:return [2*j-1,2*j] if j else [0,2]
    return [2*j+1,2*j+2] if i!=n-1 else [2*j-1,2*j+1]
def main(data,checkall=True):
    rows=data['matrix']
    n=len(rows)
    k=len(rows[0])
    found=Counter()
    witness={}
    for j,c in enumerate(zip(*rows)):
        masks=fromparent(data['parents'][j],n)
        for i,s in repairs(c,masks):
            witness.setdefault((i,j),[]).append(s)
        if checkall:
            for t in topologies(rows,j):
                for i,s in repairs(c,paths(t,n)):found[i,j,s]+=1
    predicted={(i,j) for i in range(n) for j in slots(i,n)}
    print('spine',n,len(witness),'missing',sorted(predicted-set(witness))[:12],'extra',sorted(set(witness)-predicted)[:12],flush=True)
    if checkall:
        saved=json.loads(Path('alledits.json').read_text())
        assert {(i,j,s):v for i,j,a,d in saved for s,v in d}==dict(found)
        print('all edge-hull results agree',len(found),sum(found.values()))
        assert {(i,j) for i,j,s in found}==predicted
    return witness
if __name__=='__main__':
    data=json.loads(Path('windows.log').read_text(encoding='utf-8-sig').splitlines()[-2])
    main(data)

