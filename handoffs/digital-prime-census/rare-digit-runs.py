"""Recover uncapped prime runs from the exhaustive native profiles, in bounded memory."""
from pathlib import Path
import json, runpy, sys
root=Path(__file__).parent
op=runpy.run_path(str(root/'digit-run-first.py'))
end=int(sys.argv[1])
rows=[]
last=0
for p in sorted(root.glob('digit-run-*-*.txt'),key=lambda p:int(p.stem.split('-')[-2])):
    lo,hi=map(int,p.stem.split('-')[-2:])
    if hi>end:break
    assert lo==last+1
    last=hi
    with p.open() as stream:
        for line in stream:
            n,r,counts=line.split(maxsplit=2)
            if r!='16':continue
            n=int(n); cs=tuple(map(int,counts.split()))
            assert n==sum(cs) and lo<=n<=hi and all(op['prime'](op['power'](cs,k)) for k in range(1,17))
            k=17
            while op['prime'](op['power'](cs,k)):k+=1
            rows.append((n,k-1,cs))
assert last==end
from collections import Counter
print(json.dumps({'limit_nonzero':end,'exact_run_histogram_among_cap16':dict(sorted(Counter(r for _,r,_ in rows).items()))}),flush=True)
for k in range(16,max(r for _,r,_ in rows)+1):
    print(json.dumps({'required':k,'witness':op['first'](k,rows,end)}),flush=True)
