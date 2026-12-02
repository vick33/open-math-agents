"""Cross-check lattice-word counts, Vandermonde weights and the RSK prefix coupling."""
from collections import Counter
from fractions import Fraction
from itertools import combinations,product
from math import factorial,prod
import random

def delta(a):
    return prod(a[i]-a[j] for i,j in combinations(range(len(a)),2))
def frobenius(lam):
    k=len(lam)
    z=[x+k-i-1 for i,x in enumerate(lam)]
    return Fraction(factorial(sum(lam))*delta(z),prod(factorial(v) for v in z))
def advance(lam,i):
    a=list(lam);a[i]+=1;return tuple(a)
def partitions(n,k):
    def go(t,parts,cap):
        if parts==1:
            if t<=cap:yield (t,)
            return
        for a in range(min(t,cap),-1,-1):
            for rest in go(t-a,parts-1,a):yield (a,)+rest
    return go(n,k,n)
def rank(word,k):
    rows=[[] for _ in range(k)]
    for x in word:
        for row in rows:
            j=next((i for i,y in enumerate(row) if y>x),len(row))
            if j==len(row):row.append(x);break
            x,row[j]=row[j],x
        else: raise AssertionError('alphabet created too many rows')
    return tuple(map(len,rows))
def check(k,limit):
    shift=tuple(reversed(range(k))); base=delta(shift); m=k*(k-1)//2
    state={(0,)*k:1}; seen=0
    for n in range(limit+1):
        harmonic=0; brute=0
        for lam in partitions(n,k):
            got=state.get(lam,0); assert got==frobenius(lam)
            z=tuple(a+b for a,b in zip(lam,shift)); d=delta(z)
            assert sum(delta(advance(z,i)) for i in range(k))==k*d
            harmonic+=got*d//base
            nz=factorial(n+m)//prod(factorial(v) for v in z)
            brute+=nz*d
            seen+=1
        assert harmonic==k**n
        assert Fraction(brute*factorial(n),factorial(n+m))==sum(state.values())
        nxt=Counter()
        for lam,ways in state.items():
            for i in range(k):
                if i==0 or lam[i]<lam[i-1]:nxt[advance(lam,i)]+=ways
        state=nxt
    return seen

if __name__=='__main__':
    states=sum(check(k,n) for k,n in [(2,80),(3,45),(4,30),(5,23),(6,18)])
    rng=random.Random(350577)
    tested=0
    for k in range(2,7):
        for t in range(3500):
            a=[rng.randrange(k) for _ in range(rng.randrange(1,65))]
            b=[rng.randrange(k) for _ in range(rng.randrange(1,65))]
            shape=rank(a,k); r=len(a)-k*shape[-1]
            full=rank(a+b,k); tail=rank(b,k)
            for i in range(1,k+1):
                bound=sum(full[:i])-sum(tail[:i])-i*shape[-1]
                assert 0<=bound<=r
            tested+=1
    print('verified',states,'partition states and',tested,'RSK prefix couplings')
