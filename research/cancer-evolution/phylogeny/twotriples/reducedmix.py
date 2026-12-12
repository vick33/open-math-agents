from mixed import Case, Solver, monotonic
from unique import distinct
from concurrent.futures import ProcessPoolExecutor
from itertools import product
def run(job):
    n,solver=job
    g=distinct(Case(n))
    t=monotonic()
    with Solver(name=solver,bootstrap_with=g.cnf) as s:
        val=s.solve()
        ans=[n,solver,val,round(monotonic()-t,2)]
        if val:
            pos=set(s.get_model())
            ans.append([''.join(next((str(k) for k,v in enumerate(z) if g.L(v,r) in pos),'.') for z in g.w) for r in range(n-1)]+['0000.0'])
        print(*ans,flush=True)
if __name__=='__main__':
    with ProcessPoolExecutor(4) as ex:list(ex.map(run,product(range(11,17),('cadical195','kissat404'))))
