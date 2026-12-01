"""Direct modular exponentiation for actual binary windows, with no logarithmic formula."""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import math, json, random
root=Path(__file__).parent
def word(n,k):
    return pow(5,10**n,1<<(n+k+4))>>(n+4)
def exact_coefficient(prec):
    c=1;mask=(1<<prec)-1
    for j in range(prec-1):
        c=(c+(c*c<<(j+1)))&mask
    return c
def complete(k):
    first=k+1
    a=[word(n,k) for n in range(first,first+2**k+1)]
    assert sorted(a[:-1])==list(range(2**k)) and a[-1]==a[0]
    assert all(y==(5*x+3)%(2**k) for x,y in zip(a,a[1:]))
    return {"width":k,"begin":first,"words":len(a)-1}
def sample(pair):
    n,k=pair
    w=word(n,k);p=k+2
    assert w==((exact_coefficient(p)*pow(5,n,1<<p))%(1<<p))//4
    return [n,k,w.bit_count()]
if __name__=="__main__":
    rng=random.Random(379446)
    cases=[(n,rng.randrange(1,min(n,1400))) for n in [rng.randrange(20,2501) for _ in range(72)]]
    with ProcessPoolExecutor(5) as pool:
        complete_rows=list(pool.map(complete,range(1,11)))
        samples=list(pool.map(sample,cases))
    out={"complete_periods":complete_rows,"direct_samples":samples}
    (root/"power-log-direct.json").write_text(json.dumps(out,indent=2))
    print(sum(r["words"] for r in complete_rows),"words checked, plus",len(samples),"wide independent cases")
