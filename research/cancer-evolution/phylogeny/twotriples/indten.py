"""Fitch scores of all binary trees and an audit of ten-leaf exception types."""
from functools import lru_cache
from itertools import product, permutations,combinations
from math import prod
from ast import literal_eval
from pathlib import Path
from lowroot import Case
from unique import distinct
from tensearch import retain
from pysat.solvers import Solver
@lru_cache(None)
def scored(labels):
    # for each rooted binary topology return optimal state mask and score
    if len(labels)==1:return [(labels[0],0)]
    a,*rest=labels
    out=[]
    for take in range((1<<len(rest))-1):
        left=(a,)+tuple(x for j,x in enumerate(rest) if take>>j&1)
        right=tuple(x for j,x in enumerate(rest) if not (take>>j&1))
        for x,s in scored(left):
            for y,t in scored(right):
                out.append((x&y or x|y,s+t+int(not x&y)))
    return out
def failures(C):
    bits=tuple(1<<(3+i) if x=='.' else 1<<int(x) for i,x in enumerate(C))
    k=len(set(bits))
    assert k<=5
    ans=bytes(s+int(not(m&bits[-1]))>k-1 for m,s in scored(bits[:-1]))
    assert len(ans)==prod(range(1,2*len(C)-4,2))
    scored.cache_clear()
    return int.from_bytes(ans,'little')
def verify(rows):
    bad=list(map(failures,zip(*rows)))
    def count(skip=-1):
        mask=0
        for i,b in enumerate(bad):
            if i!=skip:mask|=b
        return prod(range(1,2*len(rows)-4,2))-mask.bit_count()
    return [count()]+[count(i) for i in range(len(bad))]
def audit():
    # Exhaust all labelled cubic multiplicity assignments
    pairs=list(combinations(range(4),2))
    cases=[]
    for m in product(range(4),repeat=6):
        if all(sum(a for a,p in zip(m,pairs) if x in p)==3 for x in range(4)):
            cases.append(m)
    reps={(3,0,0),(2,1,0),(1,1,1)}
    assert len(cases)==10 and {tuple(sorted(m[:3],reverse=True)) for m in cases}==reps
    assert all(m==m[::-1] for m in cases)
    print('cubic cases',len(cases),sorted(reps),flush=True)
def lowroot(rows,r):
    n=len(rows)
    root=rows[r]
    j=root.index('.')
    assert root.count('.')==1
    other=[i for i in range(5) if i!=j]
    g=distinct(Case(n))
    for k in range(-1,n-1):retain(g,k)
    ok=0
    with Solver(name='cadical195',bootstrap_with=g.cnf) as s:
        for flip,reverse in product(range(2),repeat=2):
            T=[root[-1]]+sorted(set('012')-{root[-1]},reverse=bool(reverse))
            data=[]
            for i,z in enumerate(rows):
                if i==r:continue
                a=['.' if z[k]=='.' else str(int(z[k]!=root[k])) for k in other]
                a+=['.' if z[j]=='.' else str(int(z[j])^flip),'.' if z[-1]=='.' else str(T.index(z[-1]))]
                data.append(a)
            data.sort(key=lambda x:(tuple(i for i,c in enumerate(x) if c=='.'),tuple(-int(c==str(k)) for c,u in zip(x,g.w) for k in range(len(u)))))
            assumptions=[g.L(v,i)*(1 if c==str(k) else -1) for i,row in enumerate(data) for c,vs in zip(row,g.w) for k,v in enumerate(vs)]
            ok+=int(s.solve(assumptions=assumptions))
    assert ok
    print('low anchor',r,j,'passing names',ok,flush=True)
if __name__=='__main__':
    audit()
    for path in ('tensearch.log','fullrow.log'):
        lines=Path(path).read_text().splitlines()
        rows=literal_eval(lines[1])
        print(path,rows,flush=True)
        a=verify(rows)
        b=[verify(rows[:i]+rows[i+1:])[0] for i in range(len(rows))]
        assert str(a)+' '+str(b)==lines[2]
        print('Fitch scores across 135135 trees and 10395 per row deletion',a,b,flush=True)
        for i,row in enumerate(rows):
            if row.count('.')==1 and row[-1]!='.' and sum(x[row.index('.')]=='.' for x in rows)<=2:lowroot(rows,i)
