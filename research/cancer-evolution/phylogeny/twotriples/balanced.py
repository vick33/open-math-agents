"""Necessary deletion rectangles for eight ordinary columns and two triples.
Index 0 is a largest block on each axis. A word 423 means sizes (4,2,3).
"""
from itertools import product,combinations
D=range(3)
axes=[s for k in (1,2,3) for s in combinations(D,k)]
sizes=[s for s in product(range(2,6),repeat=3) if sum(s)==9 and s[0]==max(s)]
def choices(a,b,c,i,j):
    for R,C in product(axes,repeat=2):
        if i not in R or j not in C:continue
        p,q=3-len(R),3-len(C)
        if p+q<2 or p+q==4:continue
        w=sum(a[r][t] for r in R for t in C)
        # Each underlying row test uses at most three ordinary columns.
        outside=sum(a[r][t] for r in R if r!=i for t in C)
        if outside+sum(a[i])>3 or w>5-p-q:continue
        left=[b[u] for u in D if u not in R]
        right=[c[u] for u in D if u not in C]
        if w==5-p-q:
            if max(left+right)>2:continue
        else:
            # At size <=4 a pair's endpoints need other columns' gaps.
            # At size five both endpoints have size two, also satisfying this bound.
            if p==2 and sum(left)>6-q:continue
            if q==2 and sum(right)>6-p:continue
        yield R,C
def valid(a,b,c):
    return all(any(choices(a,b,c,i,j)) for i,j in product(D,repeat=2))
def canon(a,b,c):
    return min((tuple(tuple(a[r][t] for t in Q) for r in P),tuple(b[r] for r in P),tuple(c[t] for t in Q))
               for P,Q in product([(0,1,2),(0,2,1)],repeat=2))
if __name__=='__main__':
    rows=[r for r in product(range(4),repeat=3) if sum(r) in (2,3)]
    A=[a for a in product(rows,repeat=3) if sum(map(sum,a))==8 and all(2<=sum(c)<=3 for c in zip(*a))]
    ok=[(a,b,c) for a,b,c in product(A,sizes,sizes) if valid(a,b,c) and valid(list(zip(*a)),c,b)]
    reps={canon(*item) for item in ok}
    print(len(A),len(sizes),len(ok),len(reps))
    for a,b,c in sorted(reps):
        print(a,b,c)
        for i,j in product(D,repeat=2):
            print(i,j,list(choices(a,b,c,i,j)))
