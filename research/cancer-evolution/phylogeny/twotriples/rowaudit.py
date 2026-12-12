"""Audit pivot counts using orbits on one-gap partial splits, and all final row tests."""
from pathlib import Path
from itertools import combinations
from tempfile import TemporaryDirectory
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'profile'))
from shapes import write_shapes
from tree_mixed import count
from collections import Counter
def audit():
    totals=Counter()
    for path in ('emit.log',):
        for line in Path(path).read_text().splitlines():
            case,shape,time,none,pivots,checks,size,base,found,left=line.split()
            assert none=='NONE'
            n,k,g=map(int,case.split(','))
            assert g==1
            with TemporaryDirectory() as d:
                paths=write_shapes(n,Path(d))
                txt=(Path(d)/(shape+'.txt')).read_text().splitlines()
            _,order,*splits=map(int,txt[0].split())
            perms=[list(map(int,l.split())) for l in txt[1:]]
            assert len(perms)==order
            reps=set()
            for h in range(n):
                for a in combinations(set(range(n))-{h},k):
                    b=set(range(n))-{h}-set(a)
                    if any((all((s>>r)&1 for r in a) and all(not((s>>r)&1) for r in b)) or
                           (all((s>>r)&1 for r in b) and all(not((s>>r)&1) for r in a)) for s in splits):continue
                    reps.add(min((p[h],min(tuple(sorted(p[r] for r in a)),tuple(sorted(p[r] for r in b)))) for p in perms))
            assert len(reps)==int(pivots)
            totals[case,'pivot']+=int(pivots)
            totals[case,'checks']+=int(checks)
            totals[case,'found']+=int(found)
            totals[case,'left']+=int(left)
    for k in sorted(totals):print(k,totals[k],flush=True)
def survivors():
    failures=Counter()
    data=Path('survivors.txt').read_text().splitlines()
    assert len(data)==336
    for line in data:
        rows=line.split()
        assert len(rows)==9
        assert sorted(Counter(x[0] for x in rows).values())==[1,3,5]
        assert sum(len(set(c)-{'.'})==3 for c in zip(*rows))<=1
        a=count(rows)
        assert not a[0] and min(a[1:])>0
        b=[count(rows[:i]+rows[i+1:])[0] for i in range(9)]
        assert min(b)==0
        roles=Counter(x[0] for x in rows)
        failures[tuple(sorted(roles[x[0]] for x,w in zip(rows,b) if not w))]+=1
    print('independently checked',len(data),'types of removable rows',failures,flush=True)
if __name__=='__main__':audit();survivors()
