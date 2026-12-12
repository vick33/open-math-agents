"""Sharpness for six columns with a full split. Repeat the outgroup as X."""
from tree_mixed import count
for n in (8,9,10,11,12,13,14):
    rows=['LLL..L','LL.L.L','RR..RL','L.L..R','L..RLR','LRRRL.','L.RLR.']+['RRRRR'+('.' if n==8 else 'X')]*(n-7)
    for i,c in enumerate(zip(*rows)):
        symbols=set(c)-{'.'}
        assert len(symbols)==2+int(i==5 and n>8)
        assert len(symbols)+c.count('.')<=5 and min(c.count(v) for v in symbols)>=2
    assert sum(r[0]=='L' for r in rows)==6
    v=count(rows)
    print(n,v,flush=True)
    assert v[0]==0 and min(v[1:])>0
