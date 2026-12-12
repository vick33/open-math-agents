"""Convert the initial, unscaled determinant table to canonical coefficient lists."""
from pathlib import Path
import math, json, runpy
here = Path(__file__).parent
cert = runpy.run_path(str(here/'run.py'))
vals = {}
for line in (here/'unscaled.txt').read_text().splitlines():
    r,d,q,h = map(int,line.split())
    if r<=115:
        vals[r,1] = (d,q)
    if r>1:
        vals[1,r] = (d,h)
assert len(vals)==230
D,Q,P = cert["certificate"](vals)
P=P[:-2]
g=math.gcd(*(D+Q+P))
out = {k:[v//g for v in values] for k,values in zip(('D','Q','P'),(D,Q,P))}
(here/'coefficients.json').write_text(json.dumps(out, indent=1)+'\n')
print('Coefficient counts', [(k,len(v)) for k,v in out.items()])
