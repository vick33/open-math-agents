"""Sharp full-split examples. All printed dots denote distinct singleton states."""
from tree_mixed import count
def check(rows):
    assert set(r[0] for r in rows)==set('LR')
    triple=0
    for col in zip(*rows):
        B=set(col)-{'.'}
        assert len(B) in (2,3) and min(col.count(v) for v in B)>=2
        assert len(B)+col.count('.')<=5
        triple+=len(B)==3
    assert triple<=1
    val=count(rows)
    print(len(rows),triple,rows,val)
    assert val[0]==0 and min(val[1:])>0
if __name__=='__main__':
    seven=['LR...L', 'R.L.LL', 'RL.L.R', 'R.RR.R', 'L...R.', 'RLLLL.', 'RRRRR.']
    eight=['LRRL.L', 'L..LLL', 'RRRR.L', 'R.L..R', 'R...RR', 'RLL.L.', 'RL.LL.', 'RRRRR.']
    check(seven)
    check(eight)
    for n in range(8,13):
        check(seven[:-1]+['RRRRRX']*(n-6))
    for n in range(9,13):
        check([''.join('L' if j in (i,i+1) else 'R' if i==2 or j>=6 or j==(5 if i<4 else 0) else '.' for i in [2,0,1,3,4]) for j in range(n)])
