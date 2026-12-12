"""An anchored search with one singleton gap outside the anchor and a large smaller side."""
from mixed import Case,Solver,monotonic,combinations
from unique import distinct
from tensearch import retain
from tree_mixed import count
import sys
def full(n,solver,k):
    g=distinct(Case(n))
    pick=[]
    for i in range(4):
        gate=g.V.id(('picked',i))
        pick.append(gate)
        g.add(-gate,*g.gap[i])
        for a,b in combinations(g.gap[i],2):g.add(-gate,-a,-b)
        for v in g.w[i]:
            for S in combinations(range(-1,n-1),n-k+1):
                g.add(-gate,*[g.L(v,r) for r in S])
    g.add(*pick)
    for i,j in combinations(range(6),2):
        for a,b in combinations(g.w[i],2):
            for c,d in combinations(g.w[j],2):
                g.add(-g.g(a,c),-g.g(a,d),-g.g(b,c),-g.g(b,d))
    for r in range(-1,n-1):retain(g,r)
    with Solver(name=solver,bootstrap_with=g.cnf) as s:
        t=monotonic()
        val=s.solve()
        print(n,k,solver,len(g.cnf),val,round(monotonic()-t,2),flush=True)
        if val:
            pos=set(s.get_model())
            rows=[''.join(next((str(k) for k,v in enumerate(z) if g.L(v,r) in pos),'.') for z in g.w) for r in range(n-1)]+['0000.0']
            print(rows,flush=True)
            a=count(rows)
            b=[count(rows[:i]+rows[i+1:])[0] for i in range(n)]
            print(a,b,flush=True)
            assert not a[0] and min(a[1:]+b)>0
if __name__=='__main__':
    for k in sys.argv[2:]:full(9,sys.argv[1],int(k))
