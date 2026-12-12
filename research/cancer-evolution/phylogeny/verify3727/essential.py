"""Essential away taxa in minimal rooted conflicts, direct finite check."""
from itertools import combinations
from functools import cache
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc
from time import monotonic

def test(m,h,k,q):
    # k distinguished L0 taxa. The first q must individually destroy
    # the conflict upon deletion. Remaining rows may be padded by all R.
    assert q<=k
    N=2*m-1+k
    V=IDPool()
    F=[]
    I=range(m)
    T=range(N)
    def AND(xs):
        a=V.id()
        F.extend([[-a,b] for b in xs])
        F.append([a]+[-b for b in xs])
        return a
    def OR(xs):return -AND([-a for a in xs])
    def L(i,t):return V.id(('L',i,t))
    def R(i,t):return V.id(('R',i,t))
    for i in I:
        for t in T:F.append([-L(i,t),-R(i,t)])
        if i:
            gaps=[AND([-L(i,t),-R(i,t)]) for t in T]
            F.extend(CardEnc.atmost(gaps,h,vpool=V).clauses)
    for t in range(k):F.append([L(0,t)])
    def lex(left,right):
        begin=[]
        for a,b in zip(left,right):
            F.append(begin+[a,-b])
            begin=begin+[OR([AND([a,-b]),AND([-a,b])])]
    for t in range(1,N):
        if t not in (q,k):
            lex(*([z(i,s) for i in I for z in (L,R)] for s in (t-1,t)))
    for i in range(2,m):
        lex(*([z(j,t) for t in T for z in (L,R)] for j in (i-1,i)))
    @cache
    def E(i,j,y):
        return OR([AND([L(i,t),L(j,t)]) for t in T if t!=y])
    @cache
    def D(i,j,y):
        return OR([AND([R(i,t),L(j,t)]) for t in T if t!=y])
    def conflict(S,y=-1):
        gates=[OR([D(i,j,y) for j in S if i!=j]) for i in S]
        for r in range(1,len(S)):
            for side in combinations(S,r):
                if S[0] in side:
                    gates.append(OR([E(i,j,y) for i,j in combinations(S,2) if (i in side)!=(j in side)]))
        return AND(gates)
    F.append([conflict(tuple(I))])
    for r in range(2,m):
        for S in combinations(I,r):F.append([-conflict(S)])
    for y in range(q):F.append([-conflict(tuple(I),y)])
    start=monotonic()
    with Solver(name='cadical195',bootstrap_with=F) as s:
        val=s.solve()
        print(m,h,k,q,'SAT' if val else 'UNSAT',round(monotonic()-start,3),flush=True)
        if val:
            pos=set(s.get_model())
            print([''.join('L' if L(i,t) in pos else 'R' if R(i,t) in pos else '.' for i in I) for t in T if any(L(i,t) in pos for i in I)],flush=True)
        if k+m-4>h and q>=m:assert not val
        return val
if __name__=='__main__':
    for m in (3,4,5):
        for k in (m,m+1):
            for h,q in ((k+m-5,m-1),(k+m-4,m),(k+m-5,m)):
                test(m,h,k,q)
