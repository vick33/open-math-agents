"""Essential root-class taxa in minimal rooted conflicts, direct finite check."""
from itertools import combinations
from functools import cache
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc
from time import monotonic

def test(m,b,q):
    # J is vertex zero. The last b vertices are weak T vertices.
    # Rows 0,...,q-1 are critical taxa outside R_J and in the root class of T.
    # R_T outside this set is unrestricted, allowing more critical root-class taxa.
    N=2*m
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

        if i<m-b:
            gaps=[AND([-L(i,t),-R(i,t)]) for t in T]
            F.extend(CardEnc.atmost(gaps,3-int(i==0),vpool=V).clauses)
        else:
            for t in range(q):F.append([R(i,t)])
    if b==2:
        for t in T:
            F.append([-L(m-2,t),-L(m-1,t)])
            F.append([-R(m-2,t),R(m-1,t)])
            F.append([R(m-2,t),-R(m-1,t)])
        holes=[AND([-L(m-2,t),-L(m-1,t),-R(m-1,t)]) for t in T]
        F.extend(CardEnc.atmost(holes,2,vpool=V).clauses)
    for t in range(q):
        F.append([-R(0,t)])
        F.append([L(i,t) for i in I])
    # One witness for the deep conflict, not in the root class A.
    F.append([OR([AND([L(0,t)]+[-R(i,t) for i in range(m-b,m)]) for t in range(q,N)])])
    def lex(left,right):
        begin=[]
        for a,b in zip(left,right):
            F.append(begin+[a,-b])
            begin=begin+[OR([AND([a,-b]),AND([-a,b])])]
    for t in range(1,N):
        if t!=q:
            lex(*([z(i,s) for i in I for z in (L,R)] for s in (t-1,t)))
    for i in range(2,m-b):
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
        print(m,b,q,'SAT' if val else 'UNSAT',round(monotonic()-start,3),flush=True)
        if val:
            pos=set(s.get_model())
            print([''.join('L' if L(i,t) in pos else 'R' if R(i,t) in pos else '.' for i in I) for t in T if any(L(i,t) in pos for i in I)],flush=True)

        return val
if __name__=='__main__':
    for m in (3,4,5):
        for b in range(3):
            for q in range(2,min(6,2*m-1)):
                if not test(m,b,q):break
