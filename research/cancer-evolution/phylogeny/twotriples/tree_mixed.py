"""Recount all binary displays without using rooted conflict clauses."""
from functools import cache
from ast import literal_eval
import sys
def count(rows):
    n=len(rows)
    full=(1<<n)-1
    cols=[]
    for col in zip(*rows):
        blocks=[sum(1<<j for j,c in enumerate(col) if c==side) for side in sorted(set(col)-{'.'})]
        cols.append(blocks)
    k=len(cols)
    @cache
    def allowed(s):
        return sum(1<<j for j,blocks in enumerate(cols) if sum(bool(l&s and l&~s) for l in blocks)<=1)
    @cache
    def trees(s,mask):
        if mask&~allowed(s):return 0
        if not s&(s-1):return 1
        rest=s^(s&-s)
        a=rest
        total=0
        while a:
            u=trees(a,mask)
            if u:total+=u*trees(s^a,mask)
            a=(a-1)&rest
        return total
    t=full>>1
    mask=(1<<k)-1
    ans=[trees(t,j) for j in [mask]+[mask^1<<i for i in range(k)]]
    return ans
def main(path):
    for line in open(path):
        if ' True ' not in line:continue
        n,solver,val,time,data=line.split(maxsplit=4)
        rows=literal_eval(data)
        assert len(rows)==int(n) and all('.' in r for r in rows)
        arities=[]
        for i,col in enumerate(zip(*rows)):
            B=set(col)-{'.'}
            assert len(B)==2+(i==5) and min(col.count(v) for v in B)>=2
            arities.append(len(B)+col.count('.'))
        assert max(arities)<=5 and min(arities[:4])<=4
        c=count(rows)
        print(n,solver,arities,c,flush=True)
        assert c[0]==0 and min(c[1:])>0
if __name__=='__main__':main(sys.argv[1])
