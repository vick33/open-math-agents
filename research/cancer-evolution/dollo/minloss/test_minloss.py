"""Compare loss counts and all compatibility edges with labelled tree enumeration."""
from minloss import *
from test_recognize import trees, catalogue, orbits
from random import Random
from collections import Counter

def run(n, cases):
    universe = (1<<n)-1
    allowed = catalogue(n)
    clades = [0]*(1<<n)
    for j,t in enumerate(trees(universe)):
        for s in t: clades[s] |= 1<<j
    stats = Counter()
    for cols in cases:
        candidates = allowed[0]
        for s in cols:
            candidates &= allowed[s]
        result = solve(n,cols)
        stats['cases'] += 1
        if not candidates:
            assert result is None
            continue
        stats['feasible'] += 1
        audit(n,cols,result)
        graph,forced,h = feasible_graph(n,cols)
        assert forced == [i for i,s in enumerate(cols) if not (clades[s]&candidates)]
        for i,j in combinations(h,2):
            assert (j not in graph[i]) == bool(candidates & clades[cols[i]] & clades[cols[j]])
            stats['pairs'] += 1
            if j in graph[i] and not crosses(cols[i],cols[j]): stats['hidden'] += 1
        # Dynamic tally over bitsets of all trees, by number of zero-loss columns.
        dp = [candidates]
        for s in cols:
            dp = [dp[0]] + [(a&clades[s])|b for a,b in zip(dp,dp[1:]+[0])]
        best = max(i for i,v in enumerate(dp) if v)
        assert len(result[2]) == best
    print('rows',n,'trees',len(trees(universe)),dict(stats),flush=True)

def examples(n,rng):
    for _ in range(1500):
        tree = rng.choice(trees((1<<n)-1))
        cols = [a^b for a in tree for b in tree+(0,) if a&b==b]
        yield rng.choices(cols,k=rng.randrange(1,21))
    for _ in range(1500):
        yield [rng.randrange(1<<n) for i in range(rng.randrange(1,16))]

if __name__ == '__main__':
    r = Random(3595)
    for n in range(1,6): run(n,orbits(n))
    for n in (6,7,8): run(n, examples(n,r))
    for s in ([3,6,12],[3,6,12,3,0],[3,6,12,9]):
        print('Four rows',s,solve(4,s))
