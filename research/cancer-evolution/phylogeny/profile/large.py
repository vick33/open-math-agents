from splits import Split
from pysat.solvers import Solver
from time import monotonic
def test(info):
    k,h,n,name=info
    G=Split(k,h,n,True)
    with Solver(name=name,bootstrap_with=G.cnf) as s:
        st=monotonic()
        ok=s.solve()
        print(k,h,n,name,ok,round(monotonic()-st,3),flush=True)
        if ok:
            pos=set(s.get_model())
            print(k,h,n,name,[''.join('L' if G.members(i,r) in pos else 'R' if G.exclusions(i,r) in pos else '.' for i in range(k)) for r in range(n-1)]+['R'*(k-h)+'.'*h],flush=True)
if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    jobs=[(k,h,n) for k in (6,7) for h in (2,1) for n in range(8,3*k//h+1)]
    with ProcessPoolExecutor(5) as pool:
        list(pool.map(test,[(*j,name) for name in ('cadical195','kissat404') for j in jobs]))
