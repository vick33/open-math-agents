"""Direct enumeration of the eight-leaf exceptional gap profiles with |V|=3."""
from itertools import combinations,product
from functools import lru_cache
from tree_mixed import count


def pairs(M):
    if not M:
        yield ()
        return
    b=M&-M
    for i in range(8):
        if b<(1<<i) and M&(1<<i):
            for rest in pairs(M-b-(1<<i)):yield (b+(1<<i),)+rest
@lru_cache(None)
def trees(M):
    if not M&(M-1):return [(M,)]
    t=[]
    A=(M-1)&M
    while A:
        if A&(M&-M):
            for a,b in product(trees(A),trees(M^A)):
                t.append(a+b+(M,))
        A=(A-1)&M
    return t
def add(v):
    return sum(1<<j for j in v)
def cross(B,V):
    return [v&V for v in B if v&V and v&~V]
def main():
    H=trees(127)
    assert len(H)==10395
    alltrees=(1<<len(H))-1
    bad={}
    for M in range(1,128):
        bad[M]=sum(1<<j for j,t in enumerate(H) if M in t)
    @lru_cache(None)
    def allow(C):
        possible=alltrees
        for M in bad:
            if sum(bool(M&x and x&~M) for x in C)>1:possible&=~bad[M]
        return possible
    for a,b,c in [(3,0,0),(2,1,0),(1,1,1)]:
        holes=[ij for ij,d in zip(combinations(range(4),2),[a,b,c,c,b,a]) for _ in range(d)]
        assert len(holes)==6
        choices=[]
        for i in range(4):
            support=255^add(j for j,e in enumerate(holes) if i in e)
            assert support.bit_count()==5
            choices.append([(x,support^x) for x in range(256) if x&support==x and x.bit_count()==2])
        tests=mini=0
        # Both taxa missing T have no other gap. Neither can be on V:
        # each would have to miss an ordinary column private for another taxon.
        for trio in combinations(range(6),3):
            V=add(trio)
            D=(V,255^V)
            options=[[C for C in block if len(cross(C,V))<=1 and all(x&~V for x in C)] for block in choices]
            for T in pairs(63):
                if len(cross(T,V))>1:continue
                for X in product(*options):
                    C=(D,T)+X
                    seen={w for B in C for w in cross(B,V)}
                    if any((1<<j) not in seen for j in trio):continue
                    tests+=1
                    masks=list(map(allow,C))
                    if not (masks[0]&masks[1]):continue
                    pre=[alltrees]
                    for m in masks:pre.append(pre[-1]&m)
                    if pre[-1]:continue
                    suf=alltrees
                    for j in range(5,-1,-1):
                        if not (suf&pre[j]):break
                        suf&=masks[j]
                    else:
                        mini+=1
                        rows=[''.join(next((str(k) for k,v in enumerate(B) if v&(1<<i)),'.') for B in C) for i in range(8)]
                        assert count(rows)==[0]+[(pre[j]&intersect(masks[j+1:],alltrees)).bit_count() for j in range(6)]
                        assert not all(count(rows[:j]+rows[j+1:])[0] for j in range(8)),rows
        print((a,b,c),tests,mini,'passed')
def intersect(masks,alltrees):
    for m in masks:alltrees&=m
    return alltrees
if __name__=='__main__':main()
