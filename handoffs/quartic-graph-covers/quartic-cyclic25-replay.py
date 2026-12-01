from pathlib import Path
from itertools import product
d=Path(__file__).parent
rows=[list(map(int,line.split())) for line in (d/'quartic-cyclic25.txt').read_text().splitlines()]
n,m=rows.pop(0);local=[{} for _ in range(25)]
for num,(u,v,x,ch) in enumerate(rows):
    for i in range(5):
        a,b=u*5+i,v*5+(i+x)%5
        assert b not in local[a] and a!=b
        local[a][b]=num+1;local[b][a]=-num-1
walks=set()
def go(vs,ws):
    v=vs[-1]
    if len(vs)==5:
        if vs[0] in local[v] and vs[1]<vs[-1]:walks.add(tuple(ws+[local[v][vs[0]]]))
        return
    for w,x in local[v].items():
        if w>vs[0] and w not in vs:go(vs+[w],ws+[x])
cycles=[]
for a in range(25):
    walks=set();go([a],[]);cycles.extend(walks)
assert len(cycles)==42
# Every lifted pentagon projects to a base pentagon since the base has girth five.
def assignment(i):
    data=[]
    for u,v,r,ch in rows:
        a=r
        if ch:a+=5*(i%5);i//=5
        data.append(a)
    return tuple(data)
def orbit(a):return {tuple(t*z%25 for z in a) for t in (1,6,11,16,21)}
ok=0;good=set()
for i in range(15625):
    a=assignment(i)
    if any(sum(a[abs(k)-1]*(1 if k>0 else -1) for k in c)%25==0 for c in cycles):continue
    ok+=1
    if a==min(orbit(a)):good.add(i)
others=set()
for shard in range(2):
    for row in (d/('quartic-cyclic25-'+str(shard)+'.out')).read_text().splitlines():
        i,col=row.split();i=int(i);a=assignment(i)
        assert i in good and i not in others and len(col)==125 and set(col)<=set('012')
        for (u,v,_,_),x in zip(rows,a):
            assert all(col[u*25+j]!=col[v*25+(j+x)%25] for j in range(25))
        others.add(i)
assert others==good and ok==5*len(good)
print('Independent check: ',ok,'raw cyclic tuples;',len(good),'orbits and verified 125-vertex colorings.')
