"""Compare every tile, including the histogram, sequence checksum and first maximizer."""
from pathlib import Path
import hashlib,json
d=Path(__file__).parent
files=['primitive-gpu10b.log','prim-10b50b.log','prim-50b75b.log','prim-75b100b.log','prim-100b500b.log','prim-500b750b.log','prim-750b1t.log']
def records(names):
    for name in names:
        with (d/name).open() as f:
            for line in f:
                items=line.split()
                if int(items[1])-int(items[0])==1 and int(items[1])<10**12:continue
                yield line.strip()
a=records(files)
b=records(['factor-0-500.log','factor-500-750.log','factor-750-1000.log'])
from itertools import zip_longest
digest=hashlib.sha256();end=0;cells=0
for x,y in zip_longest(a,b):
    assert x==y and x
    lo,hi=map(int,x.split(maxsplit=2)[:2]);assert lo==end and hi==min(lo+10**7,10**12+1)
    digest.update(hashlib.sha256(x.encode()).digest());cells+=1;end=hi
assert end==10**12+1 and cells==100001
print(json.dumps(dict(tiles=cells,inclusive_limit=end-1,line_digest_chain=digest.hexdigest()),indent=2))
