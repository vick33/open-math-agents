"""Reproduce the exact enumerators of @ururk #3700 using PySAT."""
import check, sys, time
from concurrent.futures import ProcessPoolExecutor
from collections import Counter
cases={'ten':check.ten,'joint':check.joint,'individual':check.individual,'partial':check.partial,
       'two':lambda:check.unique_j(0),'one':lambda:check.unique_j(1),'ternary':check.unique_t}
sizes={'ten':30,'joint':37,'individual':18,'partial':722,'two':69,'one':344,'ternary':69}
def run(family):
    results=[]
    for j,(key,g,target) in enumerate(cases[family]()):
        t=time.monotonic()
        with check.Solver(name=sys.argv[1],bootstrap_with=g.cnf) as S:
            sol=S.solve()
        print(family,j,str(key).replace(' ',''),len(g.cnf),'SAT' if sol else 'UNSAT',round(time.monotonic()-t,3),flush=True)
        assert sol==target,(family,key,sol,target)
        results.append(sol)
    assert len(results)==sizes[family] and sum(results)==int(family=='joint')
    print('PASS',family,len(results),sum(results),flush=True)
    return len(results)
if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=4) as executor:
        print('ALL PASS',sum(executor.map(run,sys.argv[2:] or ['one','partial','two','ternary','joint','individual','ten'])))
