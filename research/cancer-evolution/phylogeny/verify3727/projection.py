"""Small labelled-tree cross-check of the weak-order reduction in #3727."""
from functools import cache
from itertools import product,combinations
from collections import Counter
root=64
full=127
@cache
def trees(X):
    if X.bit_count()==1:return [(X,)]
    branch=(X-1)&X
    out=[]
    while branch:
        other=X^branch
        if branch<other:
            out.extend((X,)+u+v for u,v in product(trees(branch),trees(other)))
        branch=(branch-1)&X
    return out
@cache
def support(X,L,R):
    # All rooted clades avoiding R and containing L, root is the outgroup.
    assert not L&root and not L&R
    return sum(1<<j for j,t in enumerate(trees(X)) if not L or any(not L&~s and not s&R for s in t))
def separated(X,L,R):
    ans=0
    if not L&root:ans|=support(X,L,R)
    if not R&root:ans|=support(X,R,L)
    return ans
def pool(gap):
    for states in product((0,1,2),repeat=6):
        L=sum(1<<i for i,z in enumerate(states) if z==1)
        R=sum(1<<i for i,z in enumerate(states) if z==2) | (0 if gap else root)
        if min(L.bit_count(),R.bit_count())>=2 and (not gap or L<R):
            yield L,R
def audit(triple):
    X=63
    alltrees=(1<<len(trees(X)))-1
    # Compare pairwise hull separation to the three proposed endpoint cuts.
    direct=alltrees
    for a,b in combinations(triple,2):direct&=separated(X,a,b)
    cuts=[separated(X,a,b|c) for a,b,c in (triple,triple[1:]+triple[:1],triple[2:]+triple[:2])]
    s,t,u=cuts
    assert direct==(s&t|t&u|s&u)
    result=Counter()
    for j,k in product(pool(True),pool(False)):
        fixed=support(X,*k)
        unrooted=direct & fixed & separated(X,*j)
        after_orders=0
        for L,R in (j,j[::-1]):
            base=fixed&support(X,L,R)
            for a in triple:
                b,c=[z for z in triple if z!=a]
                if (b|c)&root:continue
                weak=base&support(X,b,a)&support(X,c,a)
                deep=weak&(support(X,c,a|b)|support(X,b,a|c))
                after_orders|=deep
                result['orders']+=1
                if weak and not deep:
                    # Delete A except x. The two deep failures must persist
                    # with the same orientation of the ordinary gap column.
                    Y=X&~a
                    projected=support(Y,k[0]&Y,k[1]&Y|root)&support(Y,L&Y,R&Y|root)
                    assert projected and not (projected&separated(Y,b,c))
                    result['projected']+=1
        assert bool(unrooted)==bool(after_orders)
        result['tables']+=1
        result['compatible']+=bool(unrooted)
    print(triple,dict(result),flush=True)
if __name__=='__main__':
    assert len(trees(63))==945
    for triple in [(3,12,48),(65,6,24),(67,12,48),(65,14,48)]:
        audit(triple)
