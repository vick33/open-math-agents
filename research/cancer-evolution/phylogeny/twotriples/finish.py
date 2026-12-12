"""Covered six-column searches for N >= 13, with counting implications."""
from mixed import Case, Solver, monotonic, combinations
import sys
def strengthen(g):
    n=g.N
    # At most 16 gaps, including the implicit root. Every row needs a gap.
    residual=16-n
    units=[]
    for r in range(n-1):
        col=[row[r] for row in g.gap]
        g.atmost(col,residual+1)
        if residual:
            for d in range(2,residual+2):
                units.append(g.disj(*(g.conj(*S) for S in combinations(col,d))))
    if units:g.atmost(units,residual)
    for i,Z in enumerate(g.gap):
        cap=2 if i>=4 else 3
        if cap>residual:g.atleast(Z,cap-residual-int(i<4))
    # No pair of blocks in each of two columns can have four nonempty corners.
    for i,j in combinations(range(6),2):
        for a,b in combinations(g.w[i],2):
            for c,d in combinations(g.w[j],2):
                g.add(-g.g(a,c),-g.g(a,d),-g.g(b,c),-g.g(b,d))
    return g

def test(n,name):
    g=strengthen(Case(n))
    with Solver(name=name,bootstrap_with=g.cnf) as s:
        since=monotonic()
        result=s.solve()
        print(n,name,len(g.cnf),result,round(monotonic()-since,2),flush=True)
        if result:
            pos=set(s.get_model())
            print([''.join(next((str(k) for k,v in enumerate(z) if g.L(v,r) in pos),'.') for z in g.w) for r in range(n-1)]+['0000.0'],flush=True)
if __name__=='__main__':
    for n in sys.argv[2:]:test(int(n),sys.argv[1])
