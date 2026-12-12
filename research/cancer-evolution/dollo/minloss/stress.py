"""Larger feasible examples. Check matching lower and upper bounds without enumerating trees."""
from random import Random
from minloss import solve, audit, feasible_graph
from itertools import combinations
r=Random(3638)
pairs=edges=eligible=0
for _ in range(1200):
    n=r.randrange(9,31)
    parts=[1<<i for i in range(n)]
    clades=parts.copy()
    while len(parts)>1:
        p=parts.pop(r.randrange(len(parts))) | parts.pop(r.randrange(len(parts)))
        parts.append(p)
        clades.append(p)
    pool=sorted(set(a^b for a in clades for b in clades+[0] if a&b==b and (a^b).bit_count()>=2))
    cols=r.sample(pool,r.randint(5,min(44,len(pool))))
    result=solve(n,cols)
    assert result is not None
    audit(n,cols,result)
    g,forced,h=feasible_graph(n,cols)
    pairs+=len(g)*(len(g)-1)//2
    edges+=sum(map(len,g.values()))//2
    eligible+=len(g)
print('1200 cases on 9 through 30 rows passed. Eligible columns:',eligible,'pairs:',pairs,'edges:',edges)
