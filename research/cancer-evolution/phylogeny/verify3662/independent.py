"""Alternate SAT check for path markers. Each interval selects a disjoint pair of unions."""
from itertools import combinations
from pysat.solvers import Solver
from pysat.formula import IDPool

def test(n,deletions,h=2):
    pool=IDPool()
    formula=[]
    # Presence of marker b in column a, regardless of side.
    def p(a,b):return pool.id((a,b))
    for a in range(n):
        for subset in combinations(range(n+1),h+1):
            formula.append([p(a,b) for b in subset])
        formula.extend([[p(a,a)],[p(a,a+1)]])
    formula.extend([[p(1,0)],[p(n-2,n)]])
    for i,d,j in combinations(range(n),3):
        if d not in deletions:continue
        keys=[pool.id((i,d,j,c)) for c in range(3)]
        formula.append(keys)
        # Disjoint C(i..d-1) vs B(d+1..j)
        for a in range(i,d):
            for b in range(d+1,j+1):
                for t in range(a+1,b+1):formula.append([-keys[0],-p(a,t),-p(b,t)])
        # Disjoint B(i) vs B(d+1..j)
        for a in range(d+1,j+1):
            for t in range(i+1):formula.append([-keys[1],-p(i,t),-p(a,t)])
        # Disjoint C(j) vs C(i..d-1)
        for a in range(i,d):
            for t in range(j+1,n+1):formula.append([-keys[2],-p(j,t),-p(a,t)])
    with Solver(name='glucose42',bootstrap_with=formula) as s:
        if not s.solve():return False
        true=set(s.get_model())
        return [''.join(('B' if b<=a else 'C') if p(a,b) in true else '.' for b in range(n+1)) for a in range(n)]
if __name__=='__main__':
    for d in (4,5,6):
        for n in range(d,d+3):
            vals=[test(n,(0,*ds,n-1)) for ds in combinations(range(1,n-1),d-2)]
            print(d,n,len(vals),sum(map(bool,vals)),next((v for v in vals if v),None))
            if d==6:assert not any(vals)
