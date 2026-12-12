from classes import *
from itertools import permutations, combinations
import sys
@cache
def aut(X):
    n=len(X)
    return [p for p in permutations(range(n)) if all(((X[i]>>j)^(X[p[i]]>>p[j]))&1==0 for i in range(n) for j in range(i))]

@cache
def cross(a,b,k,l,X):
    group=aut(X)
    cap=[l]*b
    out=[]
    rows=[]
    def visit(i):
        if i==a:
            assert not any(cap)
            out.append(tuple(rows))
            return
        for js in combinations([j for j in range(b) if cap[j]],k):
            rows.append(sum(1<<j for j in js))
            # Compare a known prefix only when its image is completely known.
            if all(not all(h<=i for h in p[:i+1]) or rows<=[rows[h] for h in p[:i+1]] for p in group):
                for j in js:cap[j]-=1
                if max(cap)<=a-1-i:visit(i+1)
                for j in js:cap[j]+=1
            rows.pop()
    visit(0)
    return out

hist=Counter()
for a,b,x,y,k,l in cases():
    assert max(x+k,y+l)<=10
    for X in regular(a,x):
        pool=cross(a,b,k,l,tuple(X))
        for Y in regular(b,y):
            hist[a,k]+=len(pool)
            print('G',a,*X,*Y,len(pool))
            for z in pool:print(*z)
print(hist,sum(hist.values()),file=sys.stderr)
