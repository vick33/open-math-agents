"""N=16 covered table. Every ordinary column has three gaps."""
from free17 import Case,combinations,monotonic,Solver
from unique import distinct
from tree_mixed import count
import sys
def solve(pair,level,name):
    n=16
    quota=[3,3,3,3,2,2]
    for j in (pair or (5,)):quota[j]-=1
    holes=[(j,) for j,q in enumerate(quota) for _ in range(q)]
    if pair:holes.append(pair)
    assert len(holes)==n-1
    g=Case(n)
    if level:distinct(g)
    L=g.L
    for t,h in enumerate(holes):
        for j in range(6):
            g.add(g.gap[j][t] if j in h else -g.gap[j][t])
        if t and holes[t-1]==h:
            g.lex(*[[L(v,r) for v in range(13)] for r in (t-1,t)])
    for i,j in combinations(range(6),2):
        for a,b in combinations(g.w[i],2):
            for c,d in combinations(g.w[j],2):
                g.add(-g.g(a,c),-g.g(a,d),-g.g(b,c),-g.g(b,d))
    start=monotonic()
    with Solver(name=name,bootstrap_with=g.cnf) as s:
        ans=s.solve()
        print(n,name,level,pair,len(g.cnf),ans,round(monotonic()-start,3),flush=True)
        if ans:
            pos=set(s.get_model())
            rows=[''.join(next((str(k) for k,v in enumerate(z) if g.L(v,r) in pos),'.') for z in g.w) for r in range(n-1)]+['0000.0']
            print(rows,flush=True)
            a=count(rows)
            print(a,flush=True)
            assert not a[0] and min(a[1:])>0
if __name__=='__main__':
    for opt in [(),(4,5),(0,4)]:solve(opt,int(sys.argv[2]),sys.argv[1])
