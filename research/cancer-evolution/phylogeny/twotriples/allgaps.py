"""Sharpness for specified numbers of singleton gaps on a distinguished column."""
from tree_mixed import count
for g in range(4):
    for n in range(8+g,15+g):
        rows=['LLL..L','LL.L.L','RR..RL','L.L..R','L..RLR','LRRRL.','L.RLR.']+['RRRRR'+('.' if n==8 else 'X')]*(n-7-g)+['.RRRRX']*g
        for i,c in enumerate(zip(*rows)):
            symbols=set(c)-{'.'}
            assert len(symbols)==2+int(i==5 and n>8)
            assert len(symbols)+c.count('.')<=5 and min(c.count(v) for v in symbols)>=2
        side=[row[0] for row in rows]
        assert side.count('L')==6 and side.count('.')==g and side.count('R')==n-6-g
        if n>14:continue
        v=count(rows)
        print(g,n,[c.count('.') for c in zip(*rows)],v,flush=True)
        assert v[0]==0 and min(v[1:])>0
