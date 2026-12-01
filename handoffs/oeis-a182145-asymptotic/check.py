"""Exact rational local counts and limiting relative weights for fixed XORs."""
from fractions import Fraction
from math import prod
from collections import Counter

def factors(x):
    p=2
    while p*p<=x:
        if x%p==0:
            yield p
            while x%p==0: x//=p
        p+=1
    if x>1: yield x
def eta(v):
    assert v>0
    q=1<<v.bit_length()
    weights=[]
    for a in range(q):
        c=abs((a^v)-a)
        w=prod((1-Fraction(1,p*p-3*p+3) for p in factors(c) if p%2),start=Fraction(1))
        weights.append(w)
    return sum(weights)/q
if __name__=="__main__":
    for p in [3,5,7,11,13,17,19,23,29,31]:
        for c in range(p):
            survivors=sum(x%p!=0 and (x+a)%p!=0 and (x+2*a+c)%p!=0 for x in range(p) for a in range(p))
            assert survivors==(p-1)*(p-2)+(c!=0)
    for v in range(2,60,2):
        x=eta(v)
        assert (x==1)==((v&(v-1))==0)
        print(v,x,f"{float(x):.9f}")
    print("multiple-mask local counts agree for ten odd primes")