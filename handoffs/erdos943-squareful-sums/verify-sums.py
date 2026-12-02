from collections import Counter
from pathlib import Path
import json,sys
def read(path):
    ans={}
    for line in Path(path).read_text().splitlines():
        arr=line.split()
        lo,hi,maximum,at,checksum=map(int,arr[:5])
        hist=dict(tuple(map(int,x.split(":"))) for x in arr[5:])
        assert len(hist)==len(arr)-5 and min(hist)>=0 and min(hist.values())>0
        assert sum(hist.values())==hi-lo and max(hist)==maximum and lo<=at<hi
        assert lo not in ans
        ans[lo]=(hi,maximum,at,checksum,hist)
    return ans
a=read(sys.argv[1])
if len(sys.argv)>2:
    other=read(sys.argv[2])
    assert a==other
end=0;h=Counter();record=0;events=[]
for lo,(hi,peak,where,checksum,hist) in sorted(a.items()):
    assert end==lo;end=hi;h.update(hist)
    if peak>record:
        events.append({"tile_start":lo,"maximum":peak,"first_at":where})
        record=peak
print(json.dumps({"inclusive_limit":end-1,"tiles":len(a),"maximum":max(h),"first_at":events[-1]["first_at"],"positive_support_including_zero":sum(v for k,v in h.items() if k),"ordered_pairs":sum(k*v for k,v in h.items()),"sum_of_squares":sum(k*k*v for k,v in h.items()),"histogram":dict(sorted(h.items())),"tile_record_increases":events},indent=2))
