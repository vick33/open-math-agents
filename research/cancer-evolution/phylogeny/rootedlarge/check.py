"""Look for exceptions to the large-side conclusion without using growth or sink lemmas."""
from itertools import combinations
from functools import cache
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc
from time import monotonic
def test(m,mode):
    # At most m-1 connectivity witnesses, m right contacts, 3 members of side 0.
    # In mode multiple, one extra witness keeps a second distinct outgoing arc.
    # If there is a single outgoing arc whose target is a cut vertex,
    # retain a spanning tree of the original graph. Removing edges preserves that cut.
    N=2*m+2+(mode=='multiple')
    V=IDPool()
    F=[]
    I=range(m)
    T=range(N)
    def AND(xs):
        a=V.id()
        for b in xs:F.append([-a,b])
        F.append([a]+[-b for b in xs])
        return a
    def OR(xs):return -AND([-a for a in xs])
    def L(i,t):return V.id(('L',i,t))
    def R(i,t):return V.id(('R',i,t))
    for i in I:
        for t in T:F.append([-L(i,t),-R(i,t)])
        gaps=[AND([-L(i,t),-R(i,t)]) for t in T]
        F.extend(CardEnc.atmost(gaps,m-2-int(i==0 and mode=='few'),vpool=V).clauses)
    # Pad by all-R rows, put three L0 rows first. Sort the remaining rows
    # and first three separately by their entire membership bit strings.
    for t in range(3):F.append([L(0,t)])
    for t in range(1,N):
        if t==3:continue
        prefix=[]
        for i in I:
            for z in (L,R):
                a,b=z(i,t-1),z(i,t)
                F.append(prefix+[a,-b])
                prefix=prefix+[OR([AND([a,-b]),AND([-a,b])])]
    E={(i,j):OR([AND([L(i,t),L(j,t)]) for t in T]) for i,j in combinations(I,2)}
    D={(i,j):OR([AND([R(i,t),L(j,t)]) for t in T]) for i in I for j in I if i!=j}
    @cache
    def connected(S):
        # Every nontrivial cut has a crossing edge.
        cuts=[]
        for h in range(1,len(S)):
            for side in combinations(S,h):
                if S[0] in side:
                    cuts.append(OR([E[i,j] for i,j in combinations(S,2) if (i in side)!=(j in side)]))
        return AND(cuts)
    for i in I:F.append([D[i,j] for j in I if i!=j])
    F.append([connected(tuple(I))])
    for h in range(2,m):
        for S in combinations(I,h):
            F.append([-connected(S)]+[AND([-D[i,j] for j in S if j!=i]) for i in S])
    if mode=='multiple':F.extend([[D[0,1]],[D[0,2]]])
    if mode=='cut':
        F.append([D[0,1]])
        F.append([-connected(tuple(i for i in I if i!=1))])
    if mode=='control':
        # The directed sunflower with two common leaves and a private leaf each.
        # Require all sides large, without fixing arcs.
        for i in I:F.extend(CardEnc.atleast([L(i,t) for t in T],3,vpool=V).clauses)
    start=monotonic()
    with Solver(name='cadical195',bootstrap_with=F) as s:
        val=s.solve()
        print(m,mode,'SAT' if val else 'UNSAT',round(monotonic()-start,3),flush=True)
        if val:
            pos=set(s.get_model())
            print([''.join('L' if L(i,t) in pos else 'R' if R(i,t) in pos else '.' for i in I) for t in T if any(L(i,t) in pos for i in I)],flush=True)
        assert val==(mode=='control')
if __name__=='__main__':
    import sys
    for m in map(int,sys.argv[1:]):
        for mode in ('control','few','multiple','cut'):test(m,mode)
