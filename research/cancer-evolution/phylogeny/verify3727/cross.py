"""Cross-check the two slowest families using the frozen 3727 generators."""
from concurrent.futures import ProcessPoolExecutor, wait, FIRST_COMPLETED
from itertools import zip_longest
import check, time
def verify(family,index,key,F,want):
    t=time.monotonic()
    with check.Solver(name='cadical195',bootstrap_with=F) as s:
        val=s.solve()
    print(family,index,str(key).replace(' ',''),len(F),'SAT' if val else 'UNSAT',round(time.monotonic()-t,3),flush=True)
    assert val==want==False
    return family,index
if __name__=='__main__':
    expected={'one':344,'ternary':69}
    seen=set()
    active=set()
    with ProcessPoolExecutor(max_workers=4) as pool:
        for index,cases in enumerate(zip_longest(check.unique_j(1),check.unique_t())):
            for fam,case in zip(expected,cases):
                if case is None:continue
                key,g,want=case
                active.add(pool.submit(verify,fam,index,key,g.cnf,want))
                if len(active)>=7:
                    done,active=wait(active,return_when=FIRST_COMPLETED)
                    seen.update(s.result() for s in done)
        seen.update(s.result() for s in active)
    assert seen=={(f,i) for f,n in expected.items() for i in range(n)}
    print('ALL PASS',len(seen))
