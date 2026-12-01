"""Independent prime sieve, norm enumeration via CRT, reciprocity test, direct controls."""
import argparse, json, time
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path

def primes(u):
    tab=bytearray([1])*(u+1)
    tab[:2]=bytes(2)
    for i in range(2,isqrt(u)+1):
        if tab[i]:
            tab[i*i::i]=bytes(len(tab[i*i::i]))
    return [i for i in range(2,u+1) if tab[i]]

def eligible(lo,hi):
    start=lo+(3-lo)%8
    xs=range(start,hi+1,8)
    lhs=[(x-1)//2 for x in xs];rhs=[x*x+x+1 for x in xs];factors=[[] for x in xs]
    for p in primes(hi+1):
        if p==2:continue
        inv8=pow(8,-1,p)
        roots1=[1]
        roots2=[]
        if p==3:roots2=[1]
        elif p%3==1:
            a=2
            while (w:=pow(a,(p-1)//3,p))==1:a+=1
            roots2=[w,w*w%p]
            assert roots2[0]!=roots2[1] and all((r*r+r+1)%p==0 for r in roots2)
        for ns,rs in ((lhs,roots1),(rhs,roots2)):
            for r in rs:
                for i in range((r-start)*inv8%p,len(ns),p):
                    assert ns[i]%p==0
                    while ns[i]%p==0:
                        ns[i]//=p;factors[i].append(p)
    out={}
    for i,x in enumerate(xs):
        fs=factors[i]+[k for k in (lhs[i],rhs[i]) if k>1]
        assert 2*prod(fs)==x**3-1
        if x%5!=4 and len(set(fs))==len(fs) and all(f%4==1 for f in fs):
            out[x]=sorted(fs)
    return out

@lru_cache(None)
def root_i(p):
    z=2
    while pow(z,(p-1)//2,p)==1:z+=1
    r=pow(z,(p-1)//4,p)
    assert r*r%p==p-1
    return r

def crt_norm_parts(fs):
    modulus=2
    roots=[1]
    for p in fs:
        s=root_i(p)
        inv=pow(modulus,-1,p)
        roots=[r+modulus*((sgn*s-r)*inv%p) for r in roots for sgn in (1,-1)]
        modulus*=p
    components=set()
    for r in roots:
        a,b=modulus,r
        while b*b>modulus:a,b=b,a%b
        c=isqrt(modulus-b*b)
        if c*c+b*b==modulus:components.update([b,-b,c,-c])
    return components

def jacobi(a,n):
    a%=n;sign=1
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):sign=-sign
        if n%4==a%4==3:sign=-sign
        n,a=a,n%a
    return sign if n==1 else 0

def brute_parts(n):
    return {a for a in range(-isqrt(n),isqrt(n)+1) if isqrt(n-a*a)**2==n-a*a}

def small_local(xs):
    mods=sorted(set(primes(113)+[2**n for n in range(1,11)]+[p**k for p,k in [(3,2),(3,3),(3,4),(5,2),(5,3),(7,2),(11,2),(13,2),(17,2)]]))
    for m in mods:
        squares={a*a%m for a in range(m)}
        fourths={a*a%m for a in squares}
        sums={(y+z)%m for y in fourths for z in squares}
        assert all((x**3-1)%m in sums for x in xs),m
    positives=[]
    for x in xs:
        n=x**3-1
        for d in (1,2,3):
            for a in range(1,isqrt(isqrt(n*d**4))+1):
                c=n*d**4-a**4
                if isqrt(c)**2==c:
                    positives.append([x,a,isqrt(c),d])
    return mods,positives

def verify(fn,small):
    t=time.monotonic();j=json.loads(Path(fn).read_text());fs=eligible(j['lo'],j['hi'])
    assert sorted(fs)==[row[0] for row in j['rows']]
    for x,f,c in j['rows']:
        assert fs[x]==f
        parts=crt_norm_parts(f)
        if small:
            assert parts==brute_parts(x**3-1),x
        assert sorted(a for a in parts if a%8==1 and all(jacobi(a,p)==1 for p in f))==c,x
    assert len(fs)==j['eligible'] and sum(not row[2] for row in j['rows'])==j['obstructed']
    out={'range':[j['lo'],j['hi']],'eligible':len(fs),'obstructed':j['obstructed'],'seconds':round(time.monotonic()-t,3)}
    if small:
        mods,positives=small_local(fs)
        passing={x for x,f,c in j['rows'] if c}
        assert {k[0] for k in positives}<=passing
        assert {3,27}<={k[0] for k in positives}
        assert 131 in fs and 131 not in passing
        out.update(moduli=mods,positive_fibers=sorted({k[0] for k in positives}),small_rational_witnesses=positives)
    print(json.dumps(out))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input');p.add_argument('--small',action='store_true');a=p.parse_args()
    verify(a.input,a.small)
