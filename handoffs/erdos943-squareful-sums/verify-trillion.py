"""Check interval boundaries and per-tile equality, aggregate the full ordered histogram."""
from pathlib import Path
from collections import Counter
import hashlib,json,sys
d=Path(__file__).parent
full=10**12
split=10**11
unit=10**7
def take(files):
    heads={}
    total=Counter()
    for f,lower,upper in files:
        with (d/f).open('rb') as stream:
            for raw in stream:
                raw=raw.strip()
                arr=raw.split()
                lo,hi,maximum,at,checksum=map(int,arr[:5])
                if lo==split and lower==0:continue
                assert lower<=lo<upper and lo%unit==0 and hi==min(upper,lo+unit)
                assert lo not in heads and lo<=at<hi and 0<=checksum<2**64
                bins=dict(tuple(map(int,x.split(b':'))) for x in arr[5:])
                assert len(bins)==len(arr)-5 and min(bins)>=0 and min(bins.values())>0 and max(bins)==maximum and sum(bins.values())==hi-lo
                total.update(bins)
                heads[lo]=(maximum,at,hashlib.sha256(raw).digest())
    assert sorted(heads)==list(range(0,full+1,unit))
    return heads,total
one,h=take([('census100b.log',0,split),('census100b-to-1t.log',split,full+1)])
check=len(sys.argv)>1 and sys.argv[1]=='dual'
if check:
    two,h2=take([('census-cpu100b.log',0,split),('census-cpu100b-to-500b.log',split,5*split),('census-cpu500b-to-1t.log',5*split,full+1)])
    assert one==two and h==h2
record=0;events=[]
for lo in sorted(one):
    peak,at,_=one[lo]
    if peak>record:
        events.append(dict(tile_start=lo,maximum=peak,first_at=at))
        record=peak
assert sum(h.values())==full+1
print(json.dumps(dict(inclusive_limit=full,independent_full_replays=2 if check else 1,tiles=len(one),maximum=max(h),first_at=events[-1]['first_at'],representable_including_zero=sum(v for k,v in h.items() if k),ordered_pairs=sum(k*v for k,v in h.items()),sum_of_squares=sum(k*k*v for k,v in h.items()),canonical_tile_sha256=hashlib.sha256(b''.join(one[lo][2] for lo in sorted(one))).hexdigest(),histogram=dict(sorted(h.items())),tile_record_increases=events),indent=2))
