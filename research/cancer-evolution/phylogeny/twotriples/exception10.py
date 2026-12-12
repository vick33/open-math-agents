"""Exceptional N=10 profiles without a unique ordinary gap outside D."""
from lowroot import Case
from unique import distinct
from itertools import combinations
from tensearch import retain
from tree_mixed import count
from pysat.solvers import Solver
from time import monotonic
def run():
    for a,b,c in [(3,0,0),(2,1,0),(1,1,1)]:
        holes=[(4,),(5,),(5,)]+[pair for pair,z in zip(combinations(range(4),2),[a,b,c,c,b,a]) for i in range(z)]
        assert len(holes)==9
        g=distinct(Case(10))
        for t,h in enumerate(holes):
            for i in range(6):g.add(g.gap[i][t] if i in h else -g.gap[i][t])
            if t and holes[t-1]==h:
                g.lex(*[[g.L(v,r) for v in range(13)] for r in (t-1,t)])
        for r in range(-1,9):retain(g,r)
        start=monotonic()
        with Solver(name='cadical195',bootstrap_with=g.cnf) as s:
            ans=s.solve()
            print((a,b,c),len(g.cnf),ans,round(monotonic()-start,3),flush=True)
            if ans:
                pos=set(s.get_model())
                rows=[''.join(next((str(k) for k,v in enumerate(z) if g.L(v,r) in pos),'.') for z in g.w) for r in range(9)]+['0000.0']
                print(rows,flush=True)
                x=count(rows)
                y=[count(rows[:i]+rows[i+1:])[0] for i in range(10)]
                print(x,y,flush=True)
                assert x[0]==0 and min(x[1:]+y)>0
if __name__=='__main__':run()

