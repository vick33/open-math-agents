"""Construct complete Pratt trees and a compact replay of the first thirty-one zero outputs."""
import json, math, sys
from pathlib import Path
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'deps'))
import flint
def factors(n):
    fe=flint.fmpz(n).factor()
    fs=[int(p) for p,e in fe for _ in range(int(e))]
    assert math.prod(fs)==n and all(flint.fmpz(p).is_prime() for p in fs)
    return fs
cert={}
def certify(p):
    if p<=200 or str(p) in cert:return
    fs=factors(p-1)
    w=next(a for a in range(2,p) if pow(a,p-1,p)==1 and all(pow(a,(p-1)//q,p)!=1 for q in set(fs)))
    for q in set(fs):certify(q)
    cert[str(p)]=dict(factors=fs,witness=w)
rows=[json.loads(line) for line in (root/'cycles.jsonl').read_text().splitlines()][:30]
for row in rows:
    x=row['input']; m=7*x+6
    certify(row['output'])
    for e in row['events']:
        d,g=e['d'],e['g']
        if d>64:
            fs=factors(m)
            assert all(x%p>=d for p in fs)
            e['prime_factors']=fs
            for p in set(fs): certify(p)
        e.pop('factors',None)
        x-=d+g; m-=6*(g-1)
    assert m==row['output']
out=dict(pratt=cert,rows=rows)
(root/'finite-certs31.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print('Pratt primality nodes',len(cert),'largest',max(map(int,cert)), 'events',sum(len(r['events']) for r in rows))
