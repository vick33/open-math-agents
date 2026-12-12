"""Cross-check via compatible completions of partial splits. Use every labelled test without orbit reduction."""
from functools import lru_cache
from itertools import combinations,product
from collections import Counter
import time
def check(a,b,c,h):
    start=time.monotonic()
    n=a+b+c+h
    W=(1<<(n-h))-1
    M=(1<<n)-1
    A=(1<<a)-1
    B=((1<<b)-1)<<a
    C=W^A^B
    def split(L,R):
        return min(L,R),max(L,R)
    DA,DB,DC=[split(x,W^x) for x in (A,B,C)]
    def subsets(mask):
        v=mask
        while True:
            yield v
            if v==0:return
            v=(v-1)&mask
    def cross(X,Y):
        x,y=X
        u,v=Y
        return bool(x&u and x&v and y&u and y&v)
    @lru_cache(None)
    def extend(X):
        x,y=X
        return tuple((x|u,M^(x|u)) for u in subsets(M^x^y))
    def display(F):
        def join(I,H):
            if not I:return True
            return any(join(I[1:],H+(S,)) for S in I[0] if not any(cross(S,T) for T in H))
        return join(sorted((extend(X) for X in F),key=len),())
    def tests(X,Y,Z):
        cuts=tuple(split(x,W^x) for x in (X,Y,Z))
        s,t,r=cuts
        # Both endpoints together need five or six gaps in the two ordinary splits.
        # Enumerate labelled options by gap masks alone, then every choice of side.
        gaps=[x for x in range(M+1) if 2<=x.bit_count()<=3]
        @lru_cache(None)
        def options(g):
            L=M^g
            ans=[]
            for e in subsets(L):
                # Chosen side is away from all nongap members of the third block.
                if e&Z or min(e.bit_count(),(L^e).bit_count())<2:continue
                P=split(e,L^e)
                if not any(cross(P,d) for d in cuts) and display((s,t,P)):ans.append(P)
            return ans
        ans=set()
        for g,l in combinations(gaps,2):
            if (X|Y)&~(g|l):continue
            for P,Q in product(options(g),options(l)):
                if cross(P,Q):continue
                if display((s,t,P,Q)):continue
                if not display((s,P,Q)) or not display((t,P,Q)):continue
                if not (display((s,r,P,Q)) or display((t,r,P,Q))):continue
                ans.add(tuple(sorted((P,Q))))
        return ans
    AB=tests(A,B,C)
    AC=tests(A,C,B)
    hits=Counter()
    for x,y in product(AB,AC):
        if any(cross(p,q) for p in x for q in y):continue
        L=tuple(set(x+y))
        hits['compatible pairs']+=1
        if display((DA,)+L):
            hits['single']+=1
            if display((DB,DC)+L):hits['survivors']+=1
    print((a,b,c,h),len(AB),len(AC),hits,round(time.monotonic()-start,3),flush=True)
    assert AB and AC and hits['survivors']==0
if __name__=='__main__':
    for s in [(4,2,2,2),(3,3,3,1),(3,3,3,2),(3,3,2,2)]:check(*s)
