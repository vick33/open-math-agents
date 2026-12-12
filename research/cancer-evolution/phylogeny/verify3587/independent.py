"""Decode the positive models into labelled partial splits.
Check minimality on all rooted binary trees after rooting at the extra leaf.
Independently compare oriented feasibility with an Aho decomposition and conflict criterion.
"""
from functools import cache
from itertools import product,combinations
from random import Random
from check import instances,Solver

@cache
def trees(X):
    if X.bit_count()==1:return [(X,)]
    cases=[]
    a=(X-1)&X
    while a:
        b=X^a
        if a<b:
            cases.extend(t+u+(X,) for t in trees(a) for u in trees(b))
        a=(a-1)&X
    return cases

def by_trees(n,cols):
    full=(1<<n)-1
    counts=[0]*(len(cols)+1)
    for t in trees(full):
        missing=[]
        for i,(l,r) in enumerate(cols):
            if not any((not l&~c and not r&c) or (not r&~c and not l&c) for c in t):
                missing.append(i)
        if not missing:counts[0]+=1
        if len(missing)==1:counts[1+missing[0]]+=1
    return counts

def conflict(cols):
    for size in range(2,len(cols)+1):
        for v in combinations(cols,size):
            left=0
            for l,r in v:left |= l
            if not all(r&left for l,r in v):continue
            u=v[0][0]
            prev=0
            while u!=prev:
                prev=u
                for l,r in v:
                    if l&u:u |= l
            if u==left:return size
    return 0

def aho(X,cols):
    if X.bit_count()<=1:return True
    parts=[]
    todo=X
    while todo:
        seed=todo&-todo
        while True:
            orig=seed
            for l,r in cols:
                if r&X and l&seed:seed |= l&X
            if orig==seed:break
        parts.append(seed)
        todo ^= seed
    return len(parts)>1 and all(aho(y,cols) for y in parts)

def positive():
    for engine in ('cadical195','kissat404'):
        for label,g,want in instances('controls'):
            with Solver(name=engine,bootstrap_with=g.cnf) as solver:
                assert solver.solve()
                true=set(solver.get_model())
            cols=[]
            for i in range(7):
                L=sum(1<<j for j in range(6) if g.members(i,j) in true)
                R=sum(1<<j for j in range(6) if g.exclusions(i,j) in true)
                if i<g.t:R |= 64
                assert not L&R and min(L.bit_count(),R.bit_count())>=2 and (L|R).bit_count()>=4
                cols.append((L,R))
            counts=by_trees(6,cols)
            assert counts[0]==0 and min(counts[1:])>0
            print(engine,label,cols,'counts',counts,flush=True)

def tests():
    rng=Random(3587)
    freq=[0]*10
    for _ in range(12000):
        n=rng.randrange(7,15)
        k=rng.randrange(2,10)
        full=(1<<n)-1
        cols=[]
        for i in range(k):
            gap=rng.randrange(4)
            count=rng.randrange(2,n-gap)
            a=rng.sample(range(n),n)
            l=sum(1<<j for j in a[:count])
            r=sum(1<<j for j in a[count+gap:])|(1<<n)
            cols.append((l,r))
        m=conflict(cols)
        assert aho(full,cols)==(m==0) and m<=5
        freq[m]+=1
    print('Random directed tests',freq,flush=True)
    # A size-five conflict. Left sets form a path, right sets hit the far end.
    cols=[]
    for i in range(5):
        l=3<<i
        r=(1<<(5 if i<4 else 0)) | 64
        cols.append((l,r))
    assert conflict(cols)==5 and not aho(63,cols)
    print('Connected growth bound attained by five directed columns',cols)
if __name__=='__main__':
    tests()
    positive()
