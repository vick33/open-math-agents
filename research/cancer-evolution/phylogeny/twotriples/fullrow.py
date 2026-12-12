"""An anchored search when the low split has no gaps."""
from mixed import Case,Solver,monotonic,combinations
from unique import distinct
from tensearch import retain
from tree_mixed import count
import sys
def full(n,solver):
    g=distinct(Case(n))
    # Exactly one selected split D has no gaps. Other splits may also be full.
    pick=[g.conj(*[-v for v in g.gap[i]]) for i in range(4)]
    g.add(*pick)
    for i,j in combinations(range(6),2):
        for a,b in combinations(g.w[i],2):
            for c,d in combinations(g.w[j],2):
                g.add(-g.g(a,c),-g.g(a,d),-g.g(b,c),-g.g(b,d))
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
    for n in sys.argv[2:]:full(int(n),sys.argv[1])
