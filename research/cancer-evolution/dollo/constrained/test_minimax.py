"""Brute-force the lexicographic optimum on small trees, including empty columns."""
from constrained import minimax
from test_recognize import trees
from random import Random
r=Random(3649)
for n in range(1,7):
    yes=0
    full=(1<<n)-1
    for _ in range(150):
        t=r.choice(trees(full))
        pool=[g^b for g in t for b in t+(0,) if g&b==b]
        cols=r.choices(pool,k=r.randrange(1,9))+[0]
        weights=[[r.randrange(20) for i in range(n)] for s in cols]
        allowed=[full if r.randrange(3) else r.getrandbits(n) for s in cols]
        def ok(j,b):return not b&~allowed[j]
        table=[[sum(w for i,w in enumerate(W) if b>>i&1) for b in range(1<<n)] for W in weights]
        def cost(j,b):return table[j][b]
        for exact in (False,True):
            best=None
            for tree in trees(full):
                vals=[]
                for j,s in enumerate(cols):
                    if not s:
                        options=tree if exact else (0,)
                    else:
                        options=[g^s for g in tree if s&g==s and (g==s or g^s in tree)]
                    possible=[(cost(j,b),int(bool(b))) for b in options if ok(j,b)]
                    if not possible:break
                    vals.append(min(possible))
                else:
                    pair=(max(a for a,b in vals),sum(b for a,b in vals))
                    if best is None or pair<best:best=pair
            result=minimax(n,cols,cost,ok,exact)
            if best is None:assert result is None
            else:
                yes+=1
                value,(losses,_,_)=result
                assert best==(value,sum(map(bool,losses)))
                assert max(cost(j,b) for j,b in enumerate(losses))==value
                assert all(ok(j,b) for j,b in enumerate(losses))
    print(n,yes,'feasible out of 300')
