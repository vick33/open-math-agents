"""Decode the sole joint control, enumerate all labelled tree topologies."""
from functools import cache
from itertools import product
from check import joint,Solver

@cache
def trees(X):
    if X.bit_count()==1:return [()]
    least=X&-X
    a=(X-1)&X
    out=[]
    while a:
        if a&least:
            b=X^a
            out.extend((a,b)+t+u for t,u in product(trees(a),trees(b)))
        a=(a-1)&X
    return out

def display(t,l,r):
    return any((not s&r and not l&~s) or (not s&l and not r&~s) for s in t)

for engine in ('cadical195','kissat404','glucose42'):
    key,g,target=next(z for z in joint() if z[2])
    assert key==('endpoints',2,2,2) and g.N==8 and g.k==5 and g.h==0
    with Solver(name=engine,bootstrap_with=g.cnf) as solver:
        assert solver.solve()
        true=set(solver.get_model())
    cols=[]
    for i in range(5):
        l=sum(1<<j for j in range(7) if g.members(i,j) in true)
        r=sum(1<<j for j in range(7) if g.exclusions(i,j) in true)|128
        assert not l&r and min(l.bit_count(),r.bit_count())>=2 and (l|r).bit_count()>=5
        cols.append((l,r))
    assert cols[:2]==[(3,156),(12,147)]
    assert all(l.bit_count()==2 for l,r in cols)
    assert len(trees(127))==10395
    counts=[0]*6
    for t in trees(127):
        bad=[i for i,(l,r) in enumerate(cols) if not display(t,l,r)]
        if len(bad)==0:counts[0]+=1
        if len(bad)==1:counts[bad[0]+1]+=1
    print(engine,cols,counts)
    assert counts[0]==0 and min(counts[1:])>0
