"""Direct small-projection census, no SAT. Anchor is the last leaf."""
from itertools import product,combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from math import prod
from except8 import trees
def columns(M):
    if not M:
        yield ()
        return
    b=M&-M
    for A in range(M+1):
        if A&b and A&M==A:
            for rem in columns(M^A):yield (A,)+rem
def bits(x):
    while x:
        v=x&-x
        yield v.bit_length()-1
        x^=v
def prefix(X,Y):
    return [v&Y for v in X]+[X[0]&~Y]
def viable(X,n):
    return X[0].bit_count()>=n and all(X)
def search(n):
    start=monotonic()
    t=1<<(n-1)
    M=2*t-1
    H=trees(t-1)
    assert len(H)==prod(range(1,2*n-4,2))
    universe=(1<<len(H))-1
    sides={S:sum(1<<j for j,T in enumerate(H) if S in T) for S in range(1,t)}
    @lru_cache(None)
    def display(col):
        z=universe
        for S,Y in sides.items():
            if sum(bool(S&B and B&~S) for B in col)>1:z&=~Y
        return z
    masks=list({tuple(B for B in C if B.bit_count()>=2) for C in columns(M) if sum(B.bit_count()>=2 for B in C)>=2})
    masks.sort()
    R=[];P=[];Q=[];O=[];F=[]
    for i,C in enumerate(masks):
        b=sum(C)
        gap=(M^b).bit_count()
        anchor=b&t
        if len(C)==2 and ((anchor and gap<=3) or (not anchor and gap==1)):
            O.append(i)
            if anchor and gap<=1:P.append(i)
        if anchor and ((len(C)==2 and gap<=2) or (len(C)==3 and gap==0)):Q.append(i)
        R.append(display(C))
        F.append(M^b)
    def pattern(j):
        a,b=masks[j]
        if b&t:a,b=b,a
        return tuple(0 if 1<<u&a else 1 if 1<<u&b else 2 for u in range(n-1))
    seen=set()
    pairs=[]
    for i,j in combinations(P,2):
        X=prefix(prefix([universe],R[i]),R[j])
        if not viable(X,3):continue
        code=min(tuple(sorted(zip(pattern(x),pattern(y)))) for x,y in [(i,j),(j,i)])
        if code not in seen:
            pairs.append((i,j,X))
            seen.add(code)
    print(n,len(masks),len(P),len(Q),len(O),len(pairs),flush=True)
    bytree=[sum(1<<i for i,Y in enumerate(R) if Y>>r&1) for r in range(len(H))]
    @lru_cache(None)
    def touch(X):
        z=0
        for j in bits(X):z|=bytree[j]
        return z
    ordinary=sum(1<<i for i in O)
    # Any additional U gaps that occur in a block remaining a singleton on U plus anchor
    # are represented by the singleton in that projection.
    cover=[sum(1<<i for i,f in enumerate(F) if f>>r&1) for r in range(n-1)]
    D=Counter()
    examples=[]
    for a,b,X in pairs:
        for c in set(P+Q):
            Y=prefix(X,R[c])
            if not viable(Y,2):continue
            D['prefix3']+=1
            targets=ordinary
            for z in Y:targets&=touch(z)
            for d in bits(targets):
                Z=prefix(Y,R[d])
                D['prefix4']+=1
                last=~touch(Z[0])
                if c not in P:last&=ordinary
                for z in Z[1:]:last&=touch(z)
                D['minimal']+=last.bit_count()
                for r in bits((t-1)&~(F[a]|F[b]|F[c]|F[d])):last&=cover[r]
                D['covered']+=last.bit_count()
                for e in bits(last):
                    ids=(a,b,c,d,e)
                    if any(not intersects([display(tuple(B&~(1<<r) for B in masks[x])) for x in ids]) for r in range(n)):continue
                    D['row_minimal']+=1
                    examples.append(tuple(masks[x] for x in ids))
    print(n,D,len(examples),examples[:2],round(monotonic()-start,3),flush=True)
    return examples
def intersects(Z):
    value=-1
    for x in Z:value&=x
    return value
if __name__=='__main__':
    import sys
    for n in sys.argv[1:]:search(int(n))
