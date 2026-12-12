"""Two ordinary columns in a minimal joint endpoint test at N>=10."""
from itertools import product,combinations,combinations_with_replacement
from functools import lru_cache
from collections import Counter
@lru_cache(None)
def ok(F):
    # No connected set of away sets in which every vertex has an outgoing contact.
    for k in range(2,len(F)+1):
        for S in combinations(F,k):
            U=0
            for L,R in S:U|=L
            if any(not (U&R) for L,R in S):continue
            reached=S[0][0]
            for j in range(k):
                for L,R in S:
                    if L&reached:reached|=L
            if reached==U:return False
    return True
def candidates(a,b,h):
    A=(1<<a)-1
    B=((1<<b)-1)<<a
    U=A|B
    allrows=(1<<(a+b+h))-1
    X=(A,B);Y=(B,A);Z=(U,0)
    # Include the contribution of the full root block to R only implicitly.
    # Enumerate unordered multisets of paired row symbols (0=gap,1=away,2=opposite).
    cross=list(product(range(3),repeat=2))
    E=[r for r in cross if 0 in r]
    for i,j,H in product(combinations_with_replacement(E,a),combinations_with_replacement(E,b),combinations_with_replacement(cross,h)):
        r=i+j+H
        P,Q=tuple(tuple(sum(1<<l for l,x in enumerate(v) if x==z) for z in (1,2)) for v in zip(*r))
        if P>=Q:continue
        if any(L.bit_count()<2 or (allrows^(L|R)).bit_count()>3 for L,R in [P,Q]):continue
        F=X,Y,P,Q
        if ok(F) or any(not ok(F[:i]+F[i+1:]) for i in range(4)):continue
        if not (ok((X,Z,P,Q)) or ok((Y,Z,P,Q))):continue
        yield P,Q,r
if __name__=='__main__':
    for a,b in [(2,2),(2,3),(2,4),(3,3)]:
        for h in range(3):
            C=list(candidates(a,b,h))
            print(a,b,h,len(C),C[:1],flush=True)
