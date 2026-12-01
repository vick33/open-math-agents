"""Rigorous rounded intervals for the ternary prime-pattern singular series."""
from math import isqrt,ceil
from itertools import product

LIMIT=1_000_000
DEN=10**30
def primes_to(n):
    v=bytearray(b'\x01')*(n+1)
    v[0:2]=b'\x00\x00'
    for i in range(2,isqrt(n)+1):
        if v[i]:
            v[i*i::i]=b'\x00'*((n-i*i)//i+1)
    return [i for i in range(n+1) if v[i]]
def slopes(r,p):
    return {pow(2,j,p) for j in range(1,r+1)}
def bounds(r,ps):
    assert 2<=r<=20 and (1<<(r-1))<LIMIT and 2*r<LIMIT
    lo=hi=2*DEN
    for p in ps:
        u=r if p>(1<<(r-1)) else len(slopes(r,p))
        a=(p+1-u)*p**(r-2)
        b=(p-1)**(r-1)
        lo=lo*a//b
        hi=(hi*a+b-1)//b
    return lo*(LIMIT-(r-1)**2)//LIMIT,hi
def fmt(x,upper=False):
    q,rest=divmod(x,10**24)
    if upper and rest:q+=1
    return f'{q//10**6}.{q%10**6:06d}'
if __name__=='__main__':
    P=primes_to(LIMIT)
    for p in P[:17]:
        for r in range(1,21):
            A=slopes(r,p)
            n=sum(all((x+s*y)%p for s in A) for x,y in product(range(p),repeat=2))
            assert n==(p-1)*(p+1-len(A))
    print('340 exhaustive local counts checked; every pair of residues enumerated.')
    print('p cutoff', LIMIT,'; fixed-point denominator',DEN)
    for r in (2,3,4,5,6,9,10,12,16,20):
        lo,hi=bounds(r,P)
        print(r,fmt(lo),fmt(hi,upper=True))
