from itertools import combinations as choose, permutations,product
from math import comb
from pathlib import Path
import runpy,json,sys
d=Path(__file__).parent
def get(name,fn):return runpy.run_path(str(d/name))[fn]
cycles=get('gaston-quartic-cycles.py','cycle_edges')
def brinkmann():
    return sorted({tuple(sorted((u,v))) for i in range(7) for u,v in [(i,(i+2)%7),(i,7+i),(i,7+(i-1)%7),(7+i,14+(i+1)%7),(7+i,14+(i-1)%7),(14+i,14+(i+3)%7)]})
def dodeca():
    return sorted({tuple(sorted((u,v))) for i in range(10) for u,v in [(i,(i+1)%10),(i,10+i),(10+i,10+(i+2)%10)]})
def partitions():
    e=dodeca();adj=[set() for _ in range(20)]
    for u,v in e:adj[u].add(v);adj[v].add(u)
    blocks=[a for a in choose(range(20),4) if all(v not in adj[u] and not adj[u]&adj[v] for u,v in choose(a,2))]
    def go(taken,used):
        if len(taken)==20:
            yield used
            return
        first=next(i for i in range(20) if i not in taken)
        for a in blocks:
            if a[0]==first and not taken.intersection(a):
                yield from go(taken.union(a),used+(a,))
    yield from go(set(),())
def rank(vectors):
    basis={}
    for v in vectors:
        while v:
            p=v.bit_length()-1
            if p not in basis:basis[p]=v;break
            v^=basis[p]
    return len(basis)
def oracle_col(n,edges,k):
    adj=[0 for _ in range(n)]
    for u,v in edges:adj[u]|=1<<v;adj[v]|=1<<u
    def dfs(classes,rem):
        if rem==0:return classes
        def candidates(i):return [j for j,c in enumerate(classes) if not adj[i]&c]
        i=min((i for i in range(n) if (rem>>i)&1),key=lambda i:(len(candidates(i)),-(adj[i]&rem).bit_count(),i))
        for j in candidates(i):
            c=list(classes);c[j]|=1<<i
            out=dfs(c,rem^(1<<i))
            if out is not None:return out
            if not classes[j]:break
        return None
    out=dfs([0]*k,(1<<n)-1)
    if out is None:return
    return tuple(next(j for j,mask in enumerate(out) if (mask>>i)&1) for i in range(n))
def describe(n,e):
    c=cycles(n,e,5);rank5=rank(c)
    assert not cycles(n,e,3) and not cycles(n,e,4)
    t=oracle_col(n,e,3)
    return dict(n=n,edges=e,pentagons=len(c),rank=rank5,dim=len(e)-n+1-rank5,color3=t,color4=oracle_col(n,e,4))
if __name__=='__main__':
    b=describe(21,brinkmann())
    print('Brinkmann',b['pentagons'],b['rank'],b['dim'],b['color3'],flush=True)
    by={}
    for blocks in partitions():
        e=sorted(dodeca()+[(v,20+i) for i,a in enumerate(blocks) for v in a])
        data=describe(25,e)
        k=(data['pentagons'],data['rank'],data['color3'] is None)
        if k not in by:by[k]=[0,data,blocks]
        by[k][0]+=1
    print({str(k):v[0] for k,v in by.items()})
    (d/'quartic-base-data.json').write_text(json.dumps(dict(brinkmann=b,dodeca=[dict(count=v[0],representative=v[1],blocks=v[2]) for v in by.values()])))
