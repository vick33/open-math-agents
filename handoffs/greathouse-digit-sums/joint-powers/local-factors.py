"""Exact local factors for simultaneous prime digital power sums."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod
from functools import reduce

def rank_mod(rows, p):
    a=[[x%p for x in row] for row in rows]
    if not a:
        return 0
    idx=0
    for j in range(len(a[0])):
        pivot=next((i for i in range(idx,len(a)) if a[i][j]),None)
        if pivot is None:
            continue
        a[idx],a[pivot]=a[pivot],a[idx]
        scale=pow(a[idx][j],-1,p)
        col=[v*scale%p for v in a[idx]]
        a[idx]=col
        for i in range(idx+1,len(a)):
            w=a[i][j]
            a[i]=[(x-w*y)%p for x,y in zip(a[i],col)]
        idx+=1
        if idx==len(a):
            break
    return idx

def all_nonzero_probability(rows,p):
    return sum(((-1)**k*sum(Fraction(1,p**rank_mod(sub,p)) for sub in combinations(rows,k))
                for k in range(len(rows)+1)),Fraction(0))

def prime(n):
    k=2
    while k*k<=n:
        if n%k==0:return False
        k+=1
    return n>=2

def formula(b,r):
    return Fraction(b-1,sum(gcd(n,b-1)==1 for n in range(1,b))) * prod(
        Fraction(p,p-1)**(r-p+1) for p in range(2,r+1) if prime(p))

def check():
    count=0
    for b in range(3,13):
        for r in range(1,b):
            rows=[[d**k for d in range(1,b)] for k in range(1,r+1)]
            rem=Fraction(b-1,sum(gcd(n,b-1)==1 for n in range(1,b)))
            for p in [2,3,5,7,11,13,17]:
                weight=all_nonzero_probability(rows,p)
                assert weight==Fraction(p-1,p)**min(r,p-1)
                rem*=weight/Fraction(p-1,p)**r
                if b<=6 and p in (2,3,5):
                    good=sum(all(sum(a*x for a,x in zip(row,vec))%p for row in rows)
                             for vec in product(range(p),repeat=b-1))
                    assert weight==Fraction(good,p**(b-1))
                count+=1
            assert rem==formula(b,r)
    rows=[[d**k for d in range(1,10)] for k in (1,3)]
    result=Fraction(3,2)
    for p in (2,3,5,7):
        result*=all_nonzero_probability(rows,p)/Fraction(p-1,p)**2
    assert result==Fraction(9,2)
    print(f'{count} exact subset-rank comparisons passed (bases 3..12).')
    print('Independent exhaustive coefficient enumeration passed for bases 3..6, primes 2,3,5.')
    print('Decimal power pair 1,3:', result)
    print('Decimal initial powers:')
    for r in range(1,10):print(r,formula(10,r))
if __name__=='__main__':check()
