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

def cube_free(n): return all(x<=2 for x in factors(n).values())
counts=[0,0,0]
for t in range(10001):
    A,B,C=5*t+2,22*t+9,12*t+5
    rr=[rough(n,11) for n in (A,B,C)]
    for i,(l,r,k) in enumerate([(0,1,22*A),(1,2,6*B),(0,2,12*A)]):
        if not rr[l] or not rr[r]:continue
        assert squarefree(k+1) and len(factors(k+1))==3 and len(factors(k))==4 and cube_free(k)
        counts[i]+=1
print('Exact (4,3) construction, t=0..10000 pair counts',counts)
from pathlib import Path
lines=[list(map(int,l.split())) for l in Path(__file__).with_name('omega-census.txt').read_text().splitlines()]
acc=[0]*4
for n in range(1,10001):
    nu,v=len(factors(n)),len(factors(n+1))
    u=squarefree(n+1)
    if u and v>=2 and nu==v+1:
        acc[0]+=1;acc[1]+=squarefree(n);acc[2]+=v==3
    acc[3]+=u and nu>v
assert acc==lines[0][1:] and lines[-1][1]==12702478
print('Independent trial-division census through 10000:',acc)
