"""Sharpness at nine taxa. Count all displays by rooted binary tree recursion."""
from functools import cache
from ast import literal_eval
from pathlib import Path
from math import prod
def count(rows):
    n=len(rows)
    full=(1<<n)-1
    cols=[]
    for col in zip(*rows):
        l,r=[sum(1<<j for j,c in enumerate(col) if c==side) for side in 'LR']
        assert min(l.bit_count(),r.bit_count())>=2 and n-(l|r).bit_count()<=3
        cols.append((l,r))
    assert n-(cols[0][0]|cols[0][1]).bit_count()<=2
    assert len(cols)==5
    def allowed(s):
        return sum(1<<j for j,(l,r) in enumerate(cols) if not (l&s and r&s and l&~s and r&~s))
    masks=[allowed(s) for s in range(1<<(n-1))]
    @cache
    def recurse(s,active):
        if active&~masks[s]:return 0
        if not s&(s-1):return 1
        rest=s^(s&-s)
        a=rest
        total=0
        while a:
            u=recurse(a,active)
            if u:total+=u*recurse(s^a,active)
            a=(a-1)&rest
        return total
    t=(1<<(n-1))-1
    if n<=10:assert recurse(t,0)==prod(range(1,2*n-4,2))
    ans=[recurse(t,j) for j in [31]+[31^1<<i for i in range(5)]]
    assert ans[0]==0 and min(ans[1:])>0
    return ans
if __name__=='__main__':
    data=Path('small.log').read_text().splitlines()
    for i,line in enumerate(data):
        if line.endswith(' True'):
            rows=literal_eval(data[i+1])+['RRRR.']
            assert min(sum(row[0]==side for row in rows) for side in 'LR')>=3
            print(line,rows,count(rows))
