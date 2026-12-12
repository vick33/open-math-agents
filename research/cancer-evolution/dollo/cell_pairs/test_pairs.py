"""Look for higher-order conflicts by comparing maximal independent sets with all trees."""
from helly import oracle, valid
from test_recognize import orbits, trees
from itertools import combinations
from collections import Counter
from random import Random

def maximal(bits,graph):
    # Bron-Kerbosch with pivoting on the compatibility graph.
    def visit(chosen,p,x):
        if not p:
            if not x:yield chosen
            return
        pivot=(p|x)&-(p|x)
        options=p&~graph[pivot.bit_length()-1]
        while options:
            v=options&-options
            options-=v
            neighbors=graph[v.bit_length()-1]
            yield from visit(chosen|v,p&neighbors,x&neighbors)
            p-=v
            x|=v
    yield from visit(0,bits,0)

def test(n,cases):
    m=oracle(n)
    X=(1<<n)-1
    alltrees=(1<<len(trees(X)))-1
    masks=[]
    for s in range(X+1):
        masks.append((valid(m,s,[X]),[valid(m,s,[X^(1<<i)]) for i in range(n) if not s>>i&1]))
    stats=Counter()
    for cols in cases:
        stats['cases']+=1
        T=alltrees
        for s in cols:T &= masks[s][0]
        if not T:continue
        stats['feasible']+=1
        # Identical requests are interchangeable, tautologies can always be added.
        v=sorted(set(b&T for s in cols for b in masks[s][1])-{T,0})
        stats['requests']+=len(v)
        adj=[sum(1<<j for j,y in enumerate(v) if x!=y and x&y) for x in v]
        witnesses=[]
        for clique in maximal((1<<len(v))-1,adj):
            stats['maximal']+=1
            q=T
            for i,a in enumerate(v):
                if clique>>i&1:q &= a
            assert q, (n,cols,clique)
            witnesses.append(q)
    print(n,dict(stats),flush=True)

def cases5():
    # An unconstrained co-singleton can always be added to a display.
    # Including all of them tests arbitrary subfamilies simultaneously.
    for F in orbits(5):yield F+[31^(1<<i) for i in range(5)]

def samples(n):
    r=Random(3665+n)
    X=(1<<n)-1
    for _ in range(2500):
        t=r.choice(trees(X))
        pool=sorted(set(g^l for g in t for l in t+(0,) if l&g==l and 1<(g^l).bit_count()<n-1))
        yield r.sample(pool,r.randint(2,len(pool)))+[X^(1<<i) for i in range(n)]

if __name__=='__main__':
    test(5,cases5())
    for n in range(6,9):test(n,samples(n))
