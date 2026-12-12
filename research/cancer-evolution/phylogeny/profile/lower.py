"""Count displays of the lower bounds by rooted binary tree recursion."""
from functools import cache
from math import prod
def count(rows):
    n=len(rows)
    cols=[]
    for col in zip(*rows):
        l,r=[sum(1<<j for j,c in enumerate(col) if c==side) for side in 'LR']
        assert min(l.bit_count(),r.bit_count())>=2 and n-(l|r).bit_count()<=3
        cols.append((l,r))
    k=len(cols)
    mask=(1<<k)-1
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
    ans=[recurse(t,j) for j in [mask]+[mask^1<<i for i in range(k)]]
    assert ans[0]==0 and min(ans[1:])>0
    return ans
def stringify(n,cols):
    return [''.join('L' if j in l else 'R' if j in r else '.' for l,r in cols) for j in range(n)]
def grid(p,q):
    cols=[({i,i+1},{j,j+1}) for i in range(p-1) for j in range(p,p+q-1)]
    return stringify(p+q,cols+[({0,p},{p-1,p+q-1})])
def path(n):
    extra=set(range(6,n))
    return stringify(n,[({i,i+1},{5 if i<4 else 0}|extra) for i in range(5)])
if __name__=='__main__':
    for n in range(4,12):
        if n<=7:rows=grid(n//2,n-n//2)
        elif n==8:rows=['RRR..L', '.R.L.L', '..LL.L', 'L...LR', '.L..RR', 'LLRRR.', 'L.LRL.', 'RRRRR.']
        else:rows=path(n)
        print(n,rows,count(rows))
