"""Validate the low-root clauses on a positive control and audit the case split."""
from ast import literal_eval
from itertools import product, permutations, combinations
from lowroot import Case
from pysat.solvers import Solver
from tree_mixed import count
from assigned import patterns
from pathlib import Path
from collections import Counter

def audit():
    for n in (15,16):
        # Empty deficit, one missing occurrence or one double gap.
        caps=[3,3,3,3,2,2]
        generated=set()
        for opt,holes in patterns(n):
            gaplist=holes+[(4,)]
            assert all(sum(i in a for a in gaplist)<=caps[i] for i in range(6))
            for perm in permutations(range(4)):
                p=perm+(4,5)
                generated.add(tuple(sorted(p[i] for i in opt)))
        expected=set()
        for q in product(*(range(1+x) for x in caps)):
            if sum(q)<n:continue
            for both in ([()] if sum(q)==n else combinations(range(6),2)):
                assert q[4]-int(4 in both)>0
                expected.add(both or tuple(i for i in range(6) if q[i]<caps[i]))
        assert expected==generated
        print('N',n,'labelled profiles',len(expected),'canonical cases',len(list(patterns(n))))
def anchor(rows,root):
    x=rows[root]
    assert x.count('.')==1 and x[2]=='.'
    ordinary=[0,1,3,4]
    g=Case(12)
    total=0
    for flip,reverse in product(range(2),repeat=2):
        T=[x[-1]]+sorted(set('012')-{x[-1]},reverse=bool(reverse))
        data=[]
        for i,z in enumerate(rows):
            if i==root:continue
            a=['.' if z[j]=='.' else str(int(z[j]!=x[j])) for j in ordinary]
            a+=['.' if z[2]=='.' else str(int(z[2])^flip),'.' if z[-1]=='.' else str(T.index(z[-1]))]
            data.append(a)
        assumptions=[g.L(v,r)*(1 if s==str(k) else -1) for r,row in enumerate(data) for s,vs in zip(row,g.w) for k,v in enumerate(vs)]
        with Solver(name='cadical195',bootstrap_with=g.cnf) as s:
            total+=int(s.solve(assumptions=assumptions))
    assert total>0
    return total
if __name__=='__main__':
    audit()
    rows=literal_eval(next(t.split(maxsplit=4)[4] for t in Path('mixed.log').read_text().splitlines() if t.startswith('12 cadical195 True ')))
    ans=count(rows)
    assert ans==[0,105,105,105,315,315,7425]
    print('control tree counts',ans)
    for i,r in enumerate(rows):
        if r[2]=='.':print('anchor',i,'feasible labellings',anchor(rows,i))

