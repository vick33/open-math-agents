"""Covered saturated six-column tables at 15, with one T and five ordinary splits."""
from itertools import permutations,combinations_with_replacement,combinations,product
from free17 import Case,monotonic,Solver
from tree_mixed import count
from collections import Counter
import sys
def canonical(Q):
    p=tuple(sorted(Q))
    return min(tuple(sorted(tuple(sorted(perm[j] for j in q)) for q in p)) for A in permutations(range(5)) for perm in [A+(5,)])
def patterns():
    pairs=list(combinations(range(6),2))
    triples=list(combinations(range(6),3))
    opts=[()]+[(p,) for p in pairs]+[(p,) for p in triples]+list(combinations_with_replacement(pairs,2))
    seen=set()
    for P in opts:
        t=sum(len(p)-1 for p in P)
        if sum(5 in p for p in P)>t:continue
        key=canonical(P)
        if key in seen:continue
        seen.add(key)
        # Permute the most used ordinary column to the anchor.
        j=max(range(5),key=lambda j:sum(j in p for p in key))
        Q=tuple(sorted(tuple(sorted(j if x==4 else 4 if x==j else x for x in p)) for p in key))
        quota=[3,3,3,3,2,t]
        for p in Q:
            for i in p:quota[i]-=1
        assert min(quota)>=0
        holes=[(j,) for j,q in enumerate(quota) for _ in range(q)]+list(Q)
        assert len(holes)==14
        yield Q,holes
def solve(i,Q,holes,name):
    n=15
    g=Case(n)
    L=g.L
    for t,h in enumerate(holes):
        for j in range(6):
            g.add(g.gap[j][t] if j in h else -g.gap[j][t])
        if t and holes[t-1]==h:
            g.lex(*[[L(v,r) for v in range(13)] for r in (t-1,t)])
    for a,b in combinations(g.w,2):
        for p,q in combinations(a,2):
            for r,s in combinations(b,2):
                g.add(-g.g(p,r),-g.g(p,s),-g.g(q,r),-g.g(q,s))
    start=monotonic()
    with Solver(name=name,bootstrap_with=g.cnf) as s:
        val=s.solve()
        print(i,n,name,Q,len(g.cnf),val,round(monotonic()-start,3),flush=True)
        if val:
            pos=set(s.get_model())
            rows=[''.join(next((str(k) for k,v in enumerate(z) if g.L(v,r) in pos),'.') for z in g.w) for r in range(n-1)]+['0000.0']
            print(rows,flush=True)
            a=count(rows)
            print(a,flush=True)
            assert not a[0] and min(a[1:])>0
if __name__=='__main__':
    opts=list(patterns())
    print('profiles',len(opts),[row[0] for row in opts],flush=True)
    for i,(Q,holes) in enumerate(opts):
        if i%int(sys.argv[2])==int(sys.argv[3]):solve(i,Q,holes,sys.argv[1])
