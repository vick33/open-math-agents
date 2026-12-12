"""Small labelled taxonomy with a fixed complete binary column."""
from smalltaxa import pairs,trees
from collections import Counter
from itertools import combinations
def solve(n,k):
    T=trees((1<<(n-1))-1)
    p=(1<<k)-1
    pivot=tuple(sorted((p,((1<<n)-1)^p)))
    cols=[pivot]+[z for z in pairs(n) if z!=pivot]
    if n==6:
        pair=[(1<<i)|(1<<j) for i,j in combinations(range(n),2)]
        cols.extend((a,b,c) for a,b,c in combinations(pair,3) if a|b|c==63)
    def good(t,C):return all(sum(bool(l&s and l&~s) for l in C)<=1 for s in t)
    mask=[sum(1<<j for j,t in enumerate(T) if good(t,c)) for c in cols]
    counts=Counter()
    examples={}
    def rec(start,active,deleted,indices,triple=False):
        if not active:
            counts[len(indices),triple]+=1
            examples[len(indices),triple]=[cols[i] for i in indices]
            return
        for i in range(start,len(cols)):
            if triple and len(cols[i])==3:continue
            new=active&mask[i]
            if new==active:continue
            updated=[x&mask[i] for x in deleted]+[active]
            if all(x!=new for x in updated):rec(i+1,new,updated,indices+[i],triple or len(cols[i])==3)
    rec(1,mask[0],[(1<<len(T))-1],[0])
    mx=max(k[0] for k in counts)
    print(n,k,len(T),len(cols),dict(counts),[c for (m,t),c in examples.items() if m==mx],flush=True)
if __name__=='__main__':
    for n,k in [(4,2),(5,2),(6,2),(6,3)]:solve(n,k)
