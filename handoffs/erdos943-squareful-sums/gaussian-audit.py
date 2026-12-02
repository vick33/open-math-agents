"""Compare Gaussian factorization and Cornacchia, and emit the literal coprime witnesses."""
from pathlib import Path
from math import gcd,isqrt,prod
import hashlib,json,runpy
d=Path(__file__).parent
gauss=runpy.run_path(str(d/'gaston-gaussian.py'))['gaussian_pairs']
corn=runpy.run_path(str(d/'beauty-cornacchia.py'))['cornacchia_pairs']
factors=[]
for n in range(5,400,4):
    if any(n%j==0 for j in range(2,isqrt(n)+1)):continue
    for b in range(1,isqrt(n)+1):
        a=isqrt(n-b*b)
        if a>b and a*a+b*b==n:factors.append((a,b));break
    if len(factors)==15:break
records=[]
for k in range(1,16):
    f=factors[:k];n=prod(a*a+b*b for a,b in f)
    x=gauss(f);y=corn(f)
    assert x==y==sorted(set(x)) and len(x)==2**k
    assert all(a>0 and b>0 and gcd(a,b)==1 and a*a+b*b==n for a,b in x)
    if n<20000000:
        literal=[(a,b) for a in range(1,isqrt(n)+1) if (b:=isqrt(n-a*a))>0 and a*a+b*b==n]
        assert x==literal
    digest=hashlib.sha256(''.join(f'{a} {b}\n' for a,b in x).encode()).hexdigest()
    records.append((k,n,len(x),digest))
    if k not in (12,15):continue
    ns='GaussianAt'+str(k)
    txt=['import PowerfulSortedWitness','namespace OMA.SquarefulSum',f'namespace {ns}','set_option maxHeartbeats 0','set_option maxRecDepth 1000000']
    for i in range(0,len(x),256):
        txt.append(f'def pg{i//256} : List RepWitness := ['+',\n'.join(f'⟨{a},1,{b},1⟩' for a,b in x[i:i+256])+']')
    txt+=['def rows : List RepWitness := '+' ++ '.join(f'pg{i}' for i in range(len(x)//256)),f'theorem lower : {len(x)} ≤ (primitivePairs 1 {n}).card :=', f'  cert_primitive_lower {n} rows (by decide +kernel) (by decide +kernel)','#print axioms lower',f'end {ns}','end OMA.SquarefulSum']
    (d/(ns+'.lean')).write_text('\n'.join(txt)+'\n',encoding='utf-8')
print(json.dumps(dict(factors=factors,records=records),indent=2))
