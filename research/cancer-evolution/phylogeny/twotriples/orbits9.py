"""Identify the residual nine-row obstructions up to relabelling."""
from itertools import permutations,product
from collections import Counter
from pathlib import Path
from tree_mixed import count
from indten import verify
def canon(rows):
    sizes=Counter(r[0] for r in rows)
    small,large,gap=([i for i,r in enumerate(rows) if sizes[r[0]]==s] for s in (3,5,1))
    cols=[]
    for c in list(zip(*rows))[1:]:
        cols.append([[i for i,v in enumerate(c) if v==x] for x in set(c)-{'.'}])
    best=None
    for A,B in product(permutations(range(3)),permutations(range(3,8))):
        inv=dict(zip(small+large+gap,A+B+(8,)))
        key=tuple(sorted(tuple(sorted(sum(1<<inv[i] for i in S) for S in C)) for C in cols))
        if best is None or key<best:best=key
    return [('0' if i<3 else '1' if i<8 else '.')+''.join(next((str(k) for k,x in enumerate(C) if x>>i&1),'.') for C in best) for i in range(9)]
if __name__=='__main__':
    data=Path('survivors.txt').read_text().splitlines()
    orbits=Counter(tuple(canon(s.split())) for s in data)
    print(len(orbits),sum(orbits.values()),flush=True)
    for r,m in sorted(orbits.items()):
        rows=list(r)
        a=count(rows)
        b=[count(rows[:i]+rows[i+1:])[0] for i in range(9)]
        assert verify(rows)==a
        print(m,rows,a,b,flush=True)
