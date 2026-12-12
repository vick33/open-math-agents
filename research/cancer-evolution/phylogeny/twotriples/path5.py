"""Five-split joint test with two ordinary splits and a low endpoint D."""
from itertools import permutations,combinations,product
from joint2 import ok
from collections import Counter
def candidates():
    U=63
    edges=[3<<i for i in range(5)]
    for p,q,a,b,c in permutations(range(5)):
        if p>q or b>c:continue
        P,Q,A,B,C=[edges[x] for x in (p,q,a,b,c)]
        if B&C:continue
        for rp,rq in [(1,32),(32,1)]:
            if P&rp or Q&rq:continue
            for z in range(64):
                if z.bit_count()>2 or z&A:continue
                F=((P,rp),(Q,rq),(A,U^A^z),(B,C),(C,B))
                if not ok(F) and all(ok(F[:i]+F[i+1:]) for i in range(5)):
                    yield p,q,a,b,c,P,Q,A,B,C,rp,rq,z
if __name__=='__main__':
    counts=Counter()
    for data in candidates():
        p,q,a,b,c,P,Q,A,B,C,rp,rq,z=data
        counts[p,q,a,b,c]+=1
        print(data, (A&(B|C)).bit_count())
    print(counts)
