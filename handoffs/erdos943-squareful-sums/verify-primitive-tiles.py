"""Join the four disjoint positive-primitive ranges; compare the independent Möbius totals."""
from pathlib import Path
from collections import Counter
import json
d=Path(__file__).parent
files=[('primitive-gpu10b.log',0,10**10),('prim-10b50b.log',10**10,5*10**10),('prim-50b75b.log',5*10**10,75*10**9),('prim-75b100b.log',75*10**9,10**11+1)]
h=Counter();peak=-1;earliest=0;cells=0;end=0
for name,begin,stop in files:
    assert end==begin
    for line in (d/name).read_text().splitlines():
        bits=line.split();lo,hi,m,at,checksum=map(int,bits[:5])
        if lo==stop and name==files[0][0]:continue
        bins=dict(tuple(map(int,x.split(':'))) for x in bits[5:])
        assert len(bins)==len(bits)-5 and lo==end and hi==min(lo+10**7,stop) and sum(bins.values())==hi-lo and lo<=at<hi and max(bins)==m and min(bins)>=0 and min(bins.values())>0
        if peak<m:peak=m;earliest=at
        cells+=1;h.update(bins);end=hi
    assert end==stop
tot=sum(k*v for k,v in h.items())
marks={ (x,g):v for x,g,v in (map(int,line.split()) for line in (d/'primitive-mean.log').read_text().splitlines()) }
assert tot==marks[(10**11,1)]
print(json.dumps(dict(inclusive_limit=end-1,tiles=cells,maximum=peak,first_at=earliest,ordered_positive_coprime_pairs=tot,representable=sum(v for k,v in h.items() if k),sum_of_squares=sum(k*k*v for k,v in h.items()),histogram=dict(sorted(h.items()))),indent=2))
