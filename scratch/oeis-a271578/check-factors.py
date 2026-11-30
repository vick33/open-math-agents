from pathlib import Path
import math,json
root=Path(__file__).parent
rows={}
for f in ("magic-local-0.txt","magic-local-1.txt"):
    for line in (root/f).read_text().splitlines():
        p,*coeff=map(int,line.split()); assert len(coeff)==16 and p not in rows
        rows[p]=(coeff[:8],coeff[8:])
assert set(rows)=={p for p in range(3,1025,2) if all(p%d for d in range(2,math.isqrt(p)+1))}|{1031}
counts={}
for line in (root/"magic-local-direct.txt").read_text().splitlines():
    p,s,actual=map(int,line.split())
    expected=sum(a*p**e for e,a in enumerate(rows[p][s]))
    assert expected==actual,(p,s,expected,actual)
    counts[p,s]=actual
generic=rows[1031]
exc={p:rows[p] for p in sorted(rows) if rows[p]!=generic}
result=dict(odd_primes_through_1024=len(rows)-1,generic_reference=1031,coefficients_in_increasing_degree=list(generic),exceptional_primes=exc,independent_direct={str(p):[counts[p,0],counts[p,1]] for p in [3,5,7,11]})
(root/"magic-singular-series.json").write_text(json.dumps(result,indent=2))
print(json.dumps(result))
