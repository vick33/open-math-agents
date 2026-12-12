"""Run unmodified cases with two external SAT engines in independent processes."""
from check import instances, Solver
from concurrent.futures import ProcessPoolExecutor
from time import time
import sys
def execute(job):
    family,index,engine=job
    for j,(key,g,target) in enumerate(instances(family)):
        if j==index or index<0:
            start=time()
            with Solver(name=engine,bootstrap_with=g.cnf) as s:
                v=s.solve()
            assert v is target,(family,key,engine,v)
            print(engine,family,j,str(key).replace(" ",""),len(g.cnf),'SAT' if v else 'UNSAT',round(time()-start,3),flush=True)
            if index>=0:break
if __name__=='__main__':
    engines=sys.argv[1:] or ['cadical195']
    work=[(f,j,e) for e in engines for f,j in [('double',0),('double',2),('last',0),('unique',-1),('low',-1),('double',1),('double',3),('double',4),('controls',-1)]]
    with ProcessPoolExecutor(7) as pool:
        list(pool.map(execute,work))
    print("ALL PASS")
