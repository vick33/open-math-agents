"""Generate every labelled block realization of surviving quotients."""
from functools import cache
from itertools import combinations,product
from math import prod
from collections import Counter
import json,sys

@cache
def block(a,b,r,s,same):
    edges=[]
    cap=[s]*b
    def rec(i):
        if i==a:
            assert not any(cap)
            yield tuple(edges)
            return
        need=cap[i] if same else r
        available=[j for j in range(i+1 if same else 0,b) if cap[j]]
        if same:cap[i]=0
        for js in combinations(available,need):
            for j in js:
                cap[j]-=1
                edges.append((i,j))
            if all(x<=a-i-1 for x in cap):
                yield from rec(i+1)
            for j in js:
                cap[j]+=1
                edges.pop()
        if same:cap[i]=need
    return tuple(rec(0))

def blocks(s,q):
    for i,a in enumerate(s):
        for j in range(i+1):
            b=s[j]
            options=block(a,b,q[i][j],q[j][i],i==j)
            assert options
            yield sum(s[:i]),sum(s[:j]),options

def graphs(s,q):
    choices=[]
    for I,J,opts in blocks(s,q):
        choices.append([sum(1<<(11*(I+i)+J+j) for i,j in pairs) for pairs in opts])
    for seq in product(*choices):
        yield sum(seq)

if __name__=='__main__':
    c=Counter()
    for line in sys.stdin:
        s,q,r=json.loads(line)
        c[tuple(s)]+=prod(len(z) for i,j,z in blocks(s,q))
    print(sum(c.values()),c)
