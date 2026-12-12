"""Join two distinct minimal endpoint tests with two ordinary splits apiece."""
from itertools import product,combinations,permutations,combinations_with_replacement
from functools import lru_cache
from collections import Counter
from joint2 import ok
def canon(a,b):return tuple(sorted([a,b]))
def orient(I,n):
    root=min((1<<i for i in range(n)),key=lambda t:sum(not ((a|b)&t) for a,b in I))
    for f in product(*[[(a,b)] if b&root else [(b,a)] if a&root else [(a,b),(b,a)] for a,b in I]):
        if ok(f):return True
    return False
def pairtest(X,Y):
    a,b=X
    c,d=Y
    return not(a&c and a&d and b&c and b&d)
def local(S,H,i,j,expand):
    k=3-i-j
    n=sum(map(len,S))+len(H)
    X,Y,Z=[sum(1<<l for l in V) for V in [S[i],S[j],S[k]]]
    L=[(X,Y|Z),(Y,X|Z),(X|Y,Z)]
    # Forbid an away leaf in the root block Z. One gap on Z still possible.
    opts=[[(p,q) for p,q in product(range(3),repeat=2) if not p*q],list(product(range(3),repeat=2)),list(product((0,2),repeat=2))]
    for a,b,h,c in product(*(combinations_with_replacement(O,len(V)) for O,V in zip([opts[0],opts[0],opts[1],opts[2]],[S[i],S[j],H,S[k]]))):
        patt=a+b+h+c
        if any(col.count(0)!=3 or col.count(1)<2 or col.count(2)<2 for col in zip(*patt)):continue
        pos=S[i]+S[j]+H+S[k]
        def blocks(r):
            return tuple(tuple(sum(1<<l for l,x in zip(pos,v) if x==z) for z in (1,2)) for v in zip(*r))
        P,Q=blocks(patt)
        F=tuple(L[:2])+(P,Q)
        if ok(F) or any(not ok(F[:r]+F[r+1:]) for r in range(4)):continue
        if not (ok((L[0],L[2],P,Q)) or ok((L[1],L[2],P,Q))):continue
        if not expand:yield canon(canon(*P),canon(*Q))
        else:
            for a1,b1,h1,c1 in product(*(set(permutations(p)) for p in (a,b,h,c))):
                yield canon(*[canon(*R) for R in blocks(a1+b1+h1+c1)])
def solve(a,b,c,h):
    S=[list(range(a)),list(range(a,a+b)),list(range(a+b,a+b+c))]
    n=a+b+c+h
    H=list(range(n-h,n))
    W=(1<<(n-h))-1
    D=[canon(x,W^x) for x in [sum(1<<t for t in s) for s in S]]
    AB=set(local(S,H,0,1,False))
    AC=set(local(S,H,0,2,True))
    print((a,b,c,h),len(AB),len(AC),flush=True)
    stats=Counter()
    for P,Q in product(AB,AC):
        F=tuple(sorted(set(P+Q)))
        if not all(pairtest(x,y) for x in P for y in Q):continue
        stats['pair']+=1
        if not orient(F+(D[0],),n):continue
        stats['A']+=1
        if not orient(F+(D[1],D[2]),n):continue
        stats['BC']+=1
        if stats['BC']==1:print(P,Q,D,flush=True)
    print(stats,flush=True)
    ok.cache_clear()
if __name__=='__main__':
    for s in [(4,2,2,2),(3,3,3,1),(3,3,3,2),(3,3,2,2)]:solve(*s)
