"""Verify the explicit generalized construction by trial division on finite test cases."""
from math import gcd,isqrt
from itertools import combinations
def factors(n):
    ans={}
    d=2
    while d*d<=n:
        while n%d==0:
            ans[d]=ans.get(d,0)+1
            n//=d
        d+=1 if d==2 else 2
    if n>1: ans[n]=1
    return ans
def squarefree(n): return all(x==1 for x in factors(n).values())
def prime(x): return x>1 and len(factors(x))==1 and squarefree(x)
def least_b(h,d):
    s=2 if h%4==2 else 1
    u=h//s
    for b in range(2,100000):
        if b%9!=2 or len(factors(b))!=d+(s==2) or not squarefree(b+1) or gcd(b,u)>1:continue
        if h%2 and b%2 or h%4==0 and b%4!=1 or h%4==2 and b%4:continue
        return s,b
    raise ValueError((h,d))
def rough(n,cut):
    fs=factors(n)
    return len(fs)==2 and min(fs)>cut and all(x==1 for x in fs.values())
def check(h,d):
    s,b=least_b(h,d)
    u=h//s;g=gcd(b+1,u)
    om=len(factors(b+1))-len(factors(g));Q=1
    for p in range(5,500):
        if not om: break
        if prime(p) and (b*(b+1)*h)%p:
            Q*=p;om-=1
    assert not om
    B=b*(b+1)//(s*g); H=u//g; C=b*b//s
    r=(-H*pow(B,-1,Q))%Q if Q>1 else 0
    forms=[(Q,r),(B,(B*r+H)//Q),(C*Q,C*r+u)]
    prod=lambda t:(forms[0][0]*t+forms[0][1])*(forms[1][0]*t+forms[1][1])*(forms[2][0]*t+forms[2][1])
    assert all(gcd(a,v)==1 for a,v in forms)
    assert all(any(prod(t)%p for t in range(p)) for p in [2,3])
    cases=[(0,1,b*(b+1),s*g*Q),(1,2,b*s*g*Q,s*(b+1)),(0,2,b*b,s)]
    for i,j,lo,hi in cases:
        assert lo*forms[i][0]==hi*forms[j][0]
        assert lo*forms[i][1]+h==hi*forms[j][1]
        assert len(factors(lo))==len(factors(hi))+d and squarefree(hi)
    return b,forms
for h in range(1,21):
    for d in range(1,4): check(h,d)
print('All 180 witness identities and local admissibility tests passed for h=1..20, d=1..3.')
counts=[0,0,0]; first=[None,None,None]; all_n=set()
for t in range(10001):
    A,B,C=5*t+4,6*t+5,20*t+17
    vals=[A,B,C]; rr=[rough(n,5) for n in vals]
    for i,(l,r,k) in enumerate([(0,1,6*A),(1,2,10*B),(0,2,4*A)]):
        if not rr[l] or not rr[r]:continue
        assert squarefree(k+1) and len(factors(k))==1+len(factors(k+1)) and not prime(k+1)
        if first[i] is None: first[i]=(t,k)
        counts[i]+=1;all_n.add(k)
print('t=0..10000 pair counts',counts,'first (t,k)',first,'distinct witnesses',len(all_n))
