"""One fixed sole gap at low J. Cases N=15,16 up to permutations."""
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver
from lowroot import Case
import sys
def patterns(n):
    if n==16: options=[()]
    else:options=[(i,) for i in [0,4,5]]+[(0,1),(0,4),(0,5),(4,5)]
    for opt in options:
        quota=[3,3,3,3,1,2]
        for j in opt:quota[j]-=1
        holes=[(j,) for j in range(6) for _ in range(quota[j])]
        if len(opt)==2:holes.append(opt)
        assert len(holes)==n-1
        yield opt,holes
def solve(n,name):
    for opt,holes in patterns(n):
        g=Case(n)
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
            print(n,name,opt,len(g.cnf),ans,round(monotonic()-start,3),flush=True)
            if ans:
                pos=set(s.get_model())
                print([''.join(next((str(k) for k,v in enumerate(z) if g.L(v,r) in pos),'.') for z in g.w) for r in range(n-1)]+['0000.0'],flush=True)
if __name__=='__main__':
    for n in (16,15):solve(n,sys.argv[1])

