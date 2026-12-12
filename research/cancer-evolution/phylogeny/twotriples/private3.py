"""Projection with three essential taxa on V. Nonexceptional anchor."""
from mixed import Case,Solver,monotonic,combinations
from unique import distinct
from tensearch import retain
from tree_mixed import count
import sys
def zap(g):
    I=list(range(-1,g.N-1))
    for i in range(4):
        for v in g.w[i]:
            D=g.conj(*[-s for s in g.gap[i]])
            active=g.V.id(('D',v))
            g.add(-active,D)
            V=[g.L(v,r) for r in I]
            for four in combinations(V,4):g.add(-active,*[-x for x in four])
            for tail in combinations(V,g.N-2):g.add(-active,*tail)
            for k in range(5):
                if i==k:continue
                g.add(-active,*[-g.g(v,u) for u in g.w[k]])
            for r in I:
                # Private V support in one of the crossing blocks.
                W=[]
                for k in range(6):
                    if i==k:continue
                    for u in g.w[k]:
                        W.append(g.conj(g.L(u,r),g.g(u,v^1),*[-g.conj(g.L(u,z),g.L(v,z)) for z in I if z!=r]))
                g.add(-active,-g.L(v,r),*W)
    g.add(*[g.V.id(('D',v)) for v in range(8)])
def run(n,solver):
    g=distinct(Case(n))
    zap(g)
    for r in range(-1,n-1):retain(g,r)
    with Solver(name=solver,bootstrap_with=g.cnf) as s:
        t=monotonic()
        val=s.solve()
        print(n,solver,len(g.cnf),val,round(monotonic()-t,2),flush=True)
        if val:
            pos=set(s.get_model())
            rows=[''.join(next((str(k) for k,v in enumerate(z) if g.L(v,r) in pos),'.') for z in g.w) for r in range(n-1)]+['0000.0']
            print(rows,flush=True)
            a=count(rows)
            b=[count(rows[:i]+rows[i+1:])[0] for i in range(n)]
            print(a,b,flush=True)
            assert not a[0] and min(a[1:]+b)>0
if __name__=='__main__':
    for n in sys.argv[2:]:run(int(n),sys.argv[1])
