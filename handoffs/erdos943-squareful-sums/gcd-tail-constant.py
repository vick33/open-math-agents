"""Evaluate the limiting gcd-tail constant and finite dyadic interval sums."""
from math import sqrt,isqrt,gcd,exp,log1p
from bisect import bisect_right
from itertools import accumulate
import json
P=10000000
sieve=bytearray(b'\x01')*(P+1);sieve[0:2]=b'\x00\x00'
for p in range(2,isqrt(P)+1):
    if sieve[p]:sieve[p*p::p]=b'\x00'*((P-p*p)//p+1)
cap=200000
w=[1.]*(cap+1);sf=bytearray(b'\x01')*(cap+1);lh=0.;ld=0.
for p in range(2,P+1):
    if not sieve[p]:continue
    t=sqrt(p);l= t*(t+1)/(p-t+2)
    lh+=log1p((l-1)/p+l/(p*t))
    ld+=log1p(-1/(p-t+1)**2)
    if p<=cap:
        for i in range(p,cap+1,p):w[i]*=l
        if p*p<=cap:sf[p*p::p*p]=b'\x00'*((cap-p*p)//(p*p)+1)
H=exp(lh);K=exp(ld+lh);B=cap**2
terms=[]
for b in range(1,cap+1):
    m=b**3
    if m>B:break
    if not sf[b]:continue
    for a in range(1,isqrt(B//m)+1):
        v=a*a*m;terms.append((v,w[a]*w[b]/w[gcd(a,b)]/v))
terms.sort();vals=[v for v,x in terms]
assert len(vals)==len(set(vals))
# Sum a single block directly, avoiding cancellation against the mass at 1.
blocks=[]
for G in (100,10000,1000000,100000000,10000000000):
    A=bisect_right(vals,G);Z=bisect_right(vals,4*G)
    scaled=sqrt(G)*sum(x for v,x in terms[A:Z])/H
    blocks.append([G,scaled])
print(json.dumps(dict(prime_cutoff=P,delta1_truncated=exp(ld),H_truncated=H,K_truncated=K,euler_tail_lower_multiplier=1-4/P,euler_tail_upper_multiplier=exp(8/sqrt(P)),scaled_blocks_limit_one_half=blocks),indent=2))
