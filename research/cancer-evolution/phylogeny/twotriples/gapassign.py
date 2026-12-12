"""Alternative compatibility encoding for #3831. All ordinary columns contain x in R."""
from splits import Split
from itertools import combinations
from pysat.solvers import Solver
from tree_mixed import count
from time import monotonic
def test(n,m=5):
    t=monotonic()
    g=Split(m,0,n,False,False,False)
    rows=range(n-1)
    g.atmost(g.gap[0],m-3)
    g.atleast([g.exclusions(0,r) for r in rows],2)
    # Choose full descendant clusters extending the opposite assignment at J.
    A=[[g.V.id(('clade',i,r)) for r in rows] for i in range(m)]
    for i in range(m):
        for r in rows:
            a,b=g.members(i,r),g.exclusions(i,r)
            if not i:a,b=b,a
            g.add(-a,A[i][r])
            g.add(-b,-A[i][r])
    for i,j in combinations(range(m),2):
        a,b,d=[g.V.id(('choice',i,j,s)) for s in range(3)]
        g.add(a,b,d)
        for u,v in zip(A[i],A[j]):
            g.add(-a,-u,v)
            g.add(-b,u,-v)
            g.add(-d,-u,-v)
    for name in ['cadical195','kissat404']:
        with Solver(name=name,bootstrap_with=g.cnf) as s:
            sat=s.solve()
            print(n,name,len(g.cnf),sat,round(monotonic()-t,3),flush=True)
            if sat:
                pos=set(s.get_model())
                data=[''.join('1' if g.members(i,r) in pos else '0' if g.exclusions(i,r) in pos else '.' for i in range(m)) for r in rows]
                verify(data)
            assert sat==(n<=9)
def verify(data):
    a=count(data+['00000'])
    b=count(data+['10000'])
    c=count(data+['.0000'])
    print(data,a,b,c,flush=True)
    assert a[0]==0 and min(a[1:])>0 and b[0]>0 and b[0]==c[0]
if __name__=='__main__':
    verify('000.1 001.1 0.11. 0.11. 11..0 1..1. .0000 .1.00'.split())
    for n in (9,10,11):test(n)
