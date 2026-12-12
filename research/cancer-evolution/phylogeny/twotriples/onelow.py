from splits import Split
from pysat.solvers import Solver
def test(n,size):
    G=Split(5,1,n,True,False,False)
    for i in [0]:
        G.atmost(G.gap[i],2)
    G.atleast([G.members(0,r) for r in range(n-1)],size)
    G.atleast([G.exclusions(0,r) for r in range(n-1)],size-1)
    for name in ['cadical195','kissat404']:
        with Solver(name=name,bootstrap_with=G.cnf) as s:
            ok=s.solve()
            print(n,size,name,ok,flush=True)
            assert ok==(size==2)
            if ok:
                pos=set(s.get_model())
                print([''.join('L' if G.members(i,r) in pos else 'R' if G.exclusions(i,r) in pos else '.' for i in range(5)) for r in range(n-1)])
if __name__=='__main__':
    for n in range(11,15):
        for size in (3,2):test(n,size)
