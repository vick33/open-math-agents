"""Evaluate the Euler products for the limiting gcd distribution of a powerful pair."""
import math,sys
from pathlib import Path
cut=int(sys.argv[1]) if len(sys.argv)>1 else 2000000
s=bytearray(b'\x01')*(cut+1)
s[:2]=b'\x00\x00'
for p in range(2,math.isqrt(cut)+1):
    if s[p]:s[p*p::p]=b'\x00'*((cut-p*p)//p+1)
primes=[i for i in range(2,cut+1) if s[i]]
logP=math.fsum(math.log1p(-1/(p-math.sqrt(p)+1)**2) for p in primes)
base=math.exp(logP)
def correction(p,k):
    w=1/math.sqrt(p);Z=1+w*w/(1-w)
    t=lambda j:w**max(j,2)/((1-w)*Z)
    return (t(k)**2-t(k+1)**2)/(1-t(1)**2)
def weight(g):
    prod=base
    for p in primes:
        if p>g:break
        if g%p==0:
            k=0
            while g%p==0:g//=p;k+=1
            prod*=correction(p,k)
    assert g==1
    return prod
print('Euler product cutoff',cut,'number of primes',len(primes),'absolute tail bound for base',4/cut)
for line in Path(__file__).with_name('primitive-mean.log').read_text().splitlines():
    X,g,count=map(int,line.split())
    if X==10**12:print(g,format(weight(g),'.10f'),count)
