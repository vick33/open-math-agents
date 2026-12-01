from pathlib import Path
import runpy,sys,json
from itertools import product
d=Path(__file__).parent
base=runpy.run_path(str(d/'quartic-base.py'))
data=json.loads((d/'quartic-base-data.json').read_text())
def invp(rows):
    n=len(rows);a=[x[:]+[int(i==j) for j in range(n)] for i,x in enumerate(rows)]
    for j in range(n):
        pos=next(i for i in range(j,n) if a[i][j])
        a[j],a[pos]=a[pos],a[j];a[j]=[(x*a[j][j])%3 for x in a[j]]
        for k in range(n):
            if k!=j and a[k][j]:
                c=a[k][j];a[k]=[(x-c*y)%3 for x,y in zip(a[k],a[j])]
    return [r[n:] for r in a]
def productrow(r,M):
    return [sum(x*y for x,y in zip(r,c))%3 for c in zip(*M)]
def prepare(name,g):
    n,e=g['n'],g['edges'];forest=list(range(n));ch=[]
    def find(v):
        while v!=forest[v]:v=forest[v]
        return v
    for i,(u,v) in enumerate(e):
        a,b=find(u),find(v)
        if a==b:ch.append(i)
        else:forest[a]=b
    C=[]
    for mask in base['cycles'](n,e,5):
        cycle=[(i,u,v) for i,(u,v) in enumerate(e) if mask>>i&1]
        js,u,v=cycle[0];dirs={js:1}
        while v!=u:
            i,x,y=next(t for t in cycle if t[0] not in dirs and v in t[1:])
            dirs[i]=1 if x==v else 2
            v= y if x==v else x
        C.append([dirs.get(i,0) for i in ch])
    pivots={};basis=[];test=[]
    def add(c):
        row=c[:]
        for j in sorted(pivots):
            if row[j]:
                k=row[j];row=[(x-k*y)%3 for x,y in zip(row,pivots[j])]
        if not any(row):return False
        j=next(j for j,x in enumerate(row) if x);pivots[j]=[x*row[j]%3 for x in row];basis.append(c);return True
    for c in C:
        if not add(c):test.append(c)
    rank=len(basis)
    for i in range(len(ch)):
        add([int(i==j) for j in range(len(ch))])
    inv=invp(basis);checks=[productrow(c,inv) for c in test]
    assert all(productrow(b,inv)==[int(i==j) for j in range(len(ch))] for i,b in enumerate(basis))
    with (d/('quartic-'+name+'.txt')).open('w') as f:
        print(n,len(e),len(ch),rank,len(checks),file=f)
        for i,(u,v) in enumerate(e):
            print(u,v,ch.index(i) if i in ch else -1,file=f)
        for c in checks+inv:print(*c,file=f)
    print(name,len(C),rank,len(ch),len(checks))
prepare('brinkmann',data['brinkmann']);prepare('dodeca',data['dodeca'][0]['representative'])
