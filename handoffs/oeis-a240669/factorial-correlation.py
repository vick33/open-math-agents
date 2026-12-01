"""Exact enclosures for factorial-parity correlations and a direct finite benchmark."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from functools import cache
from pathlib import Path
import json,subprocess
root=Path(__file__).resolve().parent
@cache
def gamma(h):
    if h==0:return Fraction(1)
    if h==1:return Fraction(-1,3)
    if h%2==0:return gamma(h//2)
    return -(gamma(h//2)+gamma(h//2+1))/2

def bounds(p,h):
    # v2((2n+2h)!/(2n)!)=h+sum v2(n+j); for odd primes 2n is Haar uniform.
    length=h if p==2 else 2*h
    base=h if p==2 else 0
    modulus=p
    while modulus<=length:modulus*=p
    weighted=Fraction(0)
    error=Fraction(0)
    for z in range(modulus):
        total=base
        singular=False
        for j in range(1,length+1):
            t=(z+j)%modulus
            if t:
                while t%p==0:
                    total+=1
                    t//=p
            else:
                assert not singular
                singular=True
                u=modulus
                while u>1:
                    total+=1
                    u//=p
        if not singular:
            weighted+=gamma(total)/modulus
        else:
            for a in range(72):
                weighted+=Fraction(p-1,modulus*p**(a+1))*gamma(total+a)
            error+=Fraction(1,modulus*p**72)
    return weighted,error
def direct_sign(n,p):
    x=2*n
    v=0
    while x:
        x//=p
        v+=x
    return 1-2*(v.bit_count()%2)
def expected_small(lo,hi):
    vals=[[direct_sign(n,2),direct_sign(n,3)] for n in range(lo,hi+8)]
    vals=[(a,b,a*b) for a,b in vals]
    return [sum(vals[i][j]*vals[i+h][j] for i in range(hi-lo+1)) for j in range(3) for h in (1,2,3,7)]
exe=root/"factorial-correlation"
subprocess.run(["c++","-std=c++20","-O3","-march=native",str(root/"factorial-correlation.cpp"),"-o",str(exe)],check=True)
def score(interval):
    return list(map(int,subprocess.check_output([str(exe),*map(str,interval)],text=True).split()))
for lo,hi in [(1,2000),(83741001,83742003)]:
    assert score((lo,hi))==expected_small(lo,hi)
N=10**8
with ThreadPoolExecutor(12) as pool:
    sums=[sum(col) for col in zip(*pool.map(score,[(i,i+999999) for i in range(1,N+1,1000000)]))]
rows=[]
for j,subset in enumerate(((2,),(3,),(2,3))):
    for i,h in enumerate((1,2,3,7)):
        center,error=Fraction(1),Fraction(0)
        for p in subset:
            c,e=bounds(p,h)
            error=abs(center)*e+abs(c)*error+e*error
            center*=c
        value=sums[4*j+i]
        rows.append(dict(primes=subset,h=h,finite_sum=value,N=N,predicted=float(center),error_upper=str(error),center=str(center)))
        print(subset,h,value/N,float(center),flush=True)
(root/"factorial-correlation.json").write_text(json.dumps(rows,indent=2))
