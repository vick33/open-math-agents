"""Enumerate the column-minimal obstructions on four and five labelled leaves."""
from functools import cache
from collections import Counter
from profile_cover import pairs
@cache
def trees(X):
    if X.bit_count()==1:return [()]
    a=(X-1)&X
    out=[]
    while a:
        b=X^a
        if a<b:out.extend((a,b)+u+v for u in trees(a) for v in trees(b))
        a=(a-1)&X
    return out
def solve(n):
    T=trees((1<<(n-1))-1)
    cols=list(pairs(n))
    mask=[sum(1<<j for j,t in enumerate(T) if any((not l&~s and not r&s) or (not l&s and not r&~s) for s in t)) for l,r in cols]
    counts=Counter()
    examples={}
    def rec(start,active,deleted,indices):
        if not active:
            counts[len(indices)]+=1
            examples[len(indices)]=[cols[i] for i in indices]
            return
        for i in range(start,len(cols)):
            new=active&mask[i]
            if new==active:continue
            updated=[x&mask[i] for x in deleted]+[active]
            if all(x!=new for x in updated):rec(i+1,new,updated,indices+[i])
    rec(0,(1<<len(T))-1,[],[])
    print(n,len(T),len(cols),counts,examples[max(counts)])
if __name__=='__main__':
    for n in (4,5):solve(n)
