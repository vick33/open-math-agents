from pathlib import Path
from itertools import combinations
import json
d=Path(__file__).parent
gs=json.loads((d/'quartic-base-data.json').read_text())
def five(n,edges):
    adj=[{} for _ in range(n)]
    for i,(a,b) in enumerate(edges):adj[a][b]=(i,1);adj[b][a]=(i,-1)
    out={}
    for s in range(n):
        for a in adj[s]:
            if a<=s:continue
            for b in adj[a]:
                if b<=s:continue
                for c in adj[b]:
                    if c<=s or c==a:continue
                    for e in adj[c].keys() & adj[s].keys():
                        if e<=a or e==b:continue
                        path=[s,a,b,c,e,s];signed=[adj[x][y] for x,y in zip(path,path[1:])]
                        k=sum(1<<i for i,t in signed)
                        assert k not in out
                        out[k]=dict(signed)
    return list(out.values())
def inverse(a):
    n=len(a);M=[r[:]+[int(i==j) for j in range(n)] for i,r in enumerate(a)]
    for col in range(n):
        i=next(i for i in range(col,n) if M[i][col]%3);M[col],M[i]=M[i],M[col]
        fac=M[col][col]%3;M[col]=[(x*fac)%3 for x in M[col]]
        for k,r in enumerate(M):
            if k!=col:
                x=r[col];M[k]=[(y-x*z)%3 for y,z in zip(r,M[col])]
    return [r[n:] for r in M]
def mul(a,b):return [[sum(x*y for x,y in zip(row,col))%3 for col in zip(*b)] for row in a]
def verify(name,g):
    nums=iter(map(int,(d/('quartic-'+name+'.txt')).read_text().split()));n,m,k,r,t=[next(nums) for _ in range(5)]
    ed=[tuple(next(nums) for _ in range(3)) for i in range(m)]
    assert [list(e[:2]) for e in ed]==g['edges'] and k==r
    checks=[[next(nums) for _ in range(k)] for i in range(t)]
    A=[[next(nums) for _ in range(k)] for i in range(k)]
    basis=inverse(A)
    chord=[i for i,e in enumerate(ed) if e[2]>=0]
    cyc=five(n,g['edges']);true=[[c.get(i,0)%3 for i in chord] for c in cyc]
    norm=lambda row:min(tuple(row),tuple(-x%3 for x in row))
    assert sorted(map(norm,true))==sorted(map(norm,basis+mul(checks,basis)))
    # An alternative gauge uses a different spanning tree and a different set/order of independent cycles.
    parts=[{i} for i in range(n)]
    ch=[]
    for i in reversed(range(m)):
        u,v,_=ed[i];a=next(s for s in parts if u in s);b=next(s for s in parts if v in s)
        if a==b:ch.append(i)
        else:a.update(b);parts.remove(b)
    rows=[[c.get(i,0)%3 for i in ch] for c in reversed(cyc)]
    extra=[];B=[];piv={}
    for row in rows:
        z=row[:]
        for j in sorted(piv):
            f=z[j];z=[(x-f*y)%3 for x,y in zip(z,piv[j])]
        if any(z):
            j=next(j for j,x in enumerate(z) if x);piv[j]=[x*z[j]%3 for x in z];B.append(row)
        else:extra.append(row)
    assert len(B)==k
    M=mul(extra,inverse(B))
    with (d/('quartic-gray-'+name+'.txt')).open('w') as f:
        print(k,len(M),file=f)
        for row in M:print(*row,file=f)
    print(name,len(cyc),'actual graph pentagons, all source equations independently verified')
for name,g in [('brinkmann',gs['brinkmann']),('dodeca',gs['dodeca'][0]['representative'])]:verify(name,g)
