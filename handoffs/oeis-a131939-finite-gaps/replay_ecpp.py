"""Replay PARI ECPP data by exact affine arithmetic, independently of PARI."""
import concurrent.futures
import gzip
import json
import math
import runpy
import sys
from pathlib import Path
try:
    from gmpy2 import mpz as accelerated
except ImportError:
    accelerated=int

d=Path(__file__).parent
add=runpy.run_path(str(d/"gaston-crt-elliptic-add.py"))["add"]
prime64=runpy.run_path(str(d/"beauty-crt-prime64.py"))["prime64"]

def multiple(n,a,P,k):
    total=None
    for bit in bin(k)[2:]:
        total=add(n,a,total,total)
        if bit=="1": total=add(n,a,total,P)
    return total

def verify_ecpp(cert,expected):
    n=expected
    if isinstance(cert,int):
        assert cert==n and prime64(n)
        return 0
    assert isinstance(cert,list) and cert
    for node in cert:
        N,t,s,a,(x,y)=node
        assert n==N and n>3 and n%2==1 and math.gcd(n,3)==1 and t*t<4*n and s>0
        m=n+1-t
        assert m%s==0
        q=m//s
        # Exact integer comparison for q > (n^(1/4)+1)^2.
        u=q-1
        assert u>0 and u*u>n and (u*u+n)**2>(2*u+4)**2*n
        b=(y*y-x*x*x-a*x)%n
        assert math.gcd((4*a*a*a+27*b*b)%n,n)==1
        nfast=accelerated(n)
        pt=accelerated(x%n),accelerated(y%n)
        R=multiple(nfast,accelerated(a%n),pt,s)
        assert R is not None
        assert multiple(nfast,accelerated(a%n),R,q) is None
        n=q
    assert prime64(n)
    return len(cert)

def endpoint(record):
    if "interior" not in record: return 0
    h=record["h"]
    m=int(record["m"])
    assert len(record["interior"])==h-1
    for j,factors in enumerate(record["interior"],1):
        assert len(factors)==4 and all(x>1 for x in factors) and (m+j)%math.prod(factors)==0
    count=0
    for side,target in (("left",m),("right",m+h)):
        core=record[side+"_core"]
        q=int(record[side+"_prime"])
        assert prime64(core) and core**2*q==target
        count+=verify_ecpp(record[side+"_certificate"],q)
    return count

def self_test():
    sieve=bytearray(b"\1")*100001
    sieve[0:2]=b"\0\0"
    for p in range(2,math.isqrt(len(sieve))+1):
        if sieve[p]: sieve[p*p::p]=b"\0"*((len(sieve)-1-p*p)//p+1)
    assert all(prime64(n)==bool(right) for n,right in enumerate(sieve))
    assert not prime64(341550071728321) and not prime64(3825123056546413051)
    assert prime64(2**64-59)
    for n in (-1,2**64):
        try: prime64(n)
        except ValueError: pass
        else: raise AssertionError("unbounded input")
    for p in (5,7,11,13):
        for a,b in ((1,1),(0,1),(2,3)):
            if (4*a**3+27*b*b)%p==0: continue
            pts=[None]+[(x,y) for x in range(p) for y in range(p) if (y*y-x*x*x-a*x-b)%p==0]
            for P in pts:
                assert multiple(p,a,P,len(pts)) is None
                for Q in pts:
                    R=add(p,a,P,Q)
                    assert R in pts and R==add(p,a,Q,P)
                    for T in pts:
                        assert add(p,a,R,T)==add(p,a,P,add(p,a,Q,T))
    try: add(15,1,(0,1),(3,2))
    except ValueError: pass
    else: raise AssertionError("nonunit denominator")
    print("helper arithmetic checks passed",flush=True)

if __name__=="__main__":
    self_test()
    with gzip.open(sys.argv[1],"rt") as src: data=json.load(src)
    filtered=[rec for rec in data if "interior" in rec]
    with concurrent.futures.ProcessPoolExecutor(int(sys.argv[2])) as pool:
        count=sum(pool.map(endpoint,filtered))
    print("verified",len(filtered)*2,"large primes in",count,"elliptic steps and their endpoint and interior divisors",flush=True)
