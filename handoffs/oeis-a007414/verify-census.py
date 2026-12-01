#!/usr/bin/env python3
"""Verify the stored census, and optionally the external OEIS two-column b-file."""
from pathlib import Path
import csv,gzip,hashlib,io,json,sys
data=gzip.decompress(Path(__file__).with_name('klove-census.csv.gz').read_bytes())
rows=[list(map(int,r.values())) for r in csv.DictReader(io.StringIO(data.decode()))]
assert hashlib.sha256(data).hexdigest()=='29b0f81b68c04ca1817151572051ae55aff43968f8c9aca282ab6c4ca25220fa'
assert len(rows)==41538 and rows[-1]==[499979,1500207,1500207,1000858,1177492,1177332]
assert [p for p,f,fo,fe,g,b in rows if f==fe]==[2]
assert max((g-b,p) for p,f,fo,fe,g,b in rows if p>2)==(352,492113)
assert max((f-3*p,p) for p,f,fo,fe,g,b in rows if p>2)==(600,448421)
if len(sys.argv)>1:
    ref=[tuple(map(int,l.split())) for l in Path(sys.argv[1]).read_text().splitlines() if l.strip() and not l.startswith('#')]
    assert ref==[(i+1,rows[i][1]) for i in range(len(ref))]
    print('OEIS b-file entries matched:',len(ref))
print('Census verified:',len(rows),'rows')
