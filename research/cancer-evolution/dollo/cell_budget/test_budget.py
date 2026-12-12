from random import Random
from cell_budget import minimum
from test_recognize import trees
from collections import Counter

def cases(n):
    r=Random(3665+n)
    X=(1<<n)-1
    stats=Counter()
    for _ in range(160):
        t=r.choice(trees(X))
        choices=[g^b for g in t for b in t+(0,) if b&g==b and g!=b]
        cols=r.choices(choices,k=r.randint(2,7))
        weights=[[r.randint(1,3) for _ in range(n)] for s in cols]
        allowed=[X if r.random()<0.75 else r.getrandbits(n) for s in cols]
        def ok(j,b):return not b&~allowed[j]
        def weight(j,i):return weights[j][i]
        def price(j,b):return sum(w for i,w in enumerate(weights[j]) if b>>i&1)
        best=None
        for tree in trees(X):
            cost=0
            for j,s in enumerate(cols):
                cand=[price(j,g^s) for g in tree if g&s==s and (g==s or g^s in tree) and ok(j,g^s)]
                if not cand:break
                cost+=min(cand)
            else:
                if best is None or cost<best:best=cost
        k=r.randrange(7)
        answer=minimum(n,cols,k,weight,ok)
        if best is None or best>k:
            assert answer is None
            stats['impossible' if best is None else 'over budget']+=1
        else:
            assert answer[0]==best==sum(price(j,b) for j,b in enumerate(answer[1]))
            stats['positive optimum' if best else 'zero optimum']+=1
    print(n,dict(stats),flush=True)

for n in range(3,8):cases(n)
