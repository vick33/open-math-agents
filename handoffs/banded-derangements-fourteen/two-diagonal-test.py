"""Check the two-diagonal permanent formulas and their generic cyclic characteristic polynomial."""
from collections import Counter
from itertools import product
from math import comb, gcd
from pathlib import Path
import runpy
root = Path(__file__).parent
primitive = runpy.run_path(str(root/"gaston-primitive-weight-retry.py"))["primitive_weight"]
polynomial = runpy.run_path(str(root/"beauty-two-diagonal-polynomial-retry.py"))["two_diagonal_polynomial"]
open_dp = runpy.run_path(str(root/"gaston-permanent-subset.py"))["perm_subset"]
prime = 65521
def cyclic_dp(n, weights):
    dp = {0: 1}
    for i in range(n):
        after = {}
        for mask,x in dp.items():
            for delta,val in weights.items():
                bit = 1 << ((i+delta)%n)
                if mask&bit == 0:
                    nxt = mask|bit
                    after[nxt] = (after.get(nxt,0)+val*x)%prime
        dp = after
    return dp.get((1<<n)-1,0)
def cyclic(n,w,a,b):
    g = gcd(w,n)
    return pow(pow(a,n//g,prime)+pow(b,n//g,prime),g,prime)
def bm(s):
    cur,old=[1],[1]
    length,shift,last=0,1,1
    for n in range(len(s)):
        err=(s[n]+sum(cur[i]*s[n-i] for i in range(1,length+1)))%prime
        if not err:
            shift+=1
            continue
        prev=cur.copy()
        fac=err*pow(last,-1,prime)%prime
        cur.extend([0]*max(0,len(old)+shift-len(cur)))
        for i,x in enumerate(old):cur[i+shift]=(cur[i+shift]-fac*x)%prime
        if 2*length<=n:
            length,old,last,shift=n+1-length,prev,err,1
        else:shift+=1
    return cur[:length+1][::-1]
for n in range(1,15):
    counts=Counter()
    for seq in product((0,1),repeat=n):
        if all(seq!=seq[j:]+seq[:j] for j in range(1,n)):
            counts[sum(seq)]+=1
    assert [primitive(n,k) for k in range(n+1)]==[counts[k] for k in range(n+1)]
tests=0;direct_tests=0
for w in range(2,20):
    a,b=2,3
    d=w*(w-1)+2
    expected=polynomial(w,a,b,prime)
    assert len(expected)==d+1 and expected[-1]==1
    moments=[cyclic(n,w,a,b) for n in range(w+1,w+1+2*d+11)]
    assert bm(moments)==expected
    for n in range(1,2*w+2):
        g=gcd(n,w)
        for k in range(1,w):
            r=gcd(k,w);t,m=k//r,w//r
            val=sum(primitive(m*v,t*v) for v in range(1,r+1) if r%v==0 and n%(m*v)==0)
            assert val==(comb(g,k*g//w) if (k*g)%w==0 else 0)
    if w<9:
        for p in range(1,w):
            t=[a]+[0]*(w-1)+[b]
            for n in range(0,14):
                assert open_dp(n,p,w-p,t,prime)==(pow(a**(w-p)*b**p,n//w,prime) if n%w==0 else 0)
                direct_tests+=1
            for n in range(w+1,17):
                assert cyclic_dp(n,{-p:a,w-p:b})==cyclic(n,w,a,b)
                direct_tests+=1
    print("width",w,"order",d,"fresh modular BM and primitive-word coefficients agree")
    tests+=1
print(tests,"widths,",direct_tests,"direct permanent checks, exhaustive words through length 14")
