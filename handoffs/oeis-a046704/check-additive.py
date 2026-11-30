"""Cross-check exact histograms and evaluate the finite Gaussian comparison."""
from collections import Counter
import json,math
from pathlib import Path
w=Path(__file__).parent
rows={}
for part in (0,1):
    for line in (w/f"additive-1e10-{part}.txt").read_text().splitlines():
        x,b,*h=map(int,line.split());assert len(h)==180
        key=(x,b)
        if key in rows:rows[key]=[a+c for a,c in zip(rows[key],h)]
        else:rows[key]=h
truth={10**4:1229,10**5:9592,10**6:78498,10**7:664579,10**8:5761455,10**9:50847534,10**10:455052511}
assert len(rows)==len(truth)*4
sieve=bytearray([1])*1000001;sieve[:2]=bytes(2)
for i in range(2,1001):
    if sieve[i]:sieve[i*i::i]=bytes((1000000-i*i)//i+1)
smallprimes=[i for i in range(2,1000001) if sieve[i]]
vals={b:[0]*180 for b in (2,3,7,10)}
for p in smallprimes:
    for b,hist in vals.items():
        v=p;s=0
        while v:v,r=divmod(v,b);s+=r
        hist[s]+=1
for b,hist in vals.items():assert rows[1000000,b]==hist
out=[]
for (x,b),hist in sorted(rows.items()):
    assert sum(hist)==truth[x]
    v=(b+1)/6;y=(b-1)*math.log(x)/(2*math.log(b))
    cb=(b-1)/sum(math.gcd(t,b-1)==1 for t in range(1,b))
    A=sum(hist[s] for s in range(len(hist)) if sieve[s])
    pred=sum(math.exp(-(q-y)**2/(2*v*y))/math.sqrt(2*math.pi*v) for q in smallprimes[:100] if (b-1)%q)*math.log(y)/math.sqrt(y)
    exc=sum(hist[q] for q in smallprimes if q<b and (b-1)%q==0)
    assert exc==sum(1 for q in smallprimes if q<b and (b-1)%q==0)
    out.append(dict(x=x,b=b,prime_count=truth[x],additive_primes=A,exceptional_primes=exc,constant=cb,y=y,scaled_count=A*math.log(y)/(cb*truth[x]),gaussian=pred,ordinary_target_ratio=A*math.log(x)*math.log(math.log(x))/(cb*x),digit_histogram={k:f for k,f in enumerate(hist) if f}))
(w/"additive-histograms.json").write_text(json.dumps(out,indent=2))
for r in out:
    if r["x"]==10**10: print(r["b"],r["additive_primes"],round(r["scaled_count"],6),round(r["gaussian"],6),round(r["ordinary_target_ratio"],6))
