from pathlib import Path
import sys
import mpmath as mp
mp.mp.dps=35
D=Path(sys.argv[1])
b=mp.sqrt(mp.e);U=1+b;alpha=1/U
delta=1-2*mp.log(U)+4*mp.quad(lambda u:mp.log(u-1)/u,[2,U])
I0=1-mp.euler;I1=1-mp.euler-mp.stieltjes(1)
coef=4*U/b*(I1-I0**2/2)
print("delta",mp.nstr(delta,18),"predicted cutoff ratio",mp.nstr(mp.exp(-I0/U),12),"second-order coefficient",mp.nstr(coef,12))
for line in (D/"threshold-quotients.log").read_text().splitlines():
    f=line.split();x=int(f[1]);s=int(f[3]);p=int(f[5])
    print(x,s,p,mp.nstr(p/x**alpha,10),mp.nstr((mp.mpf(s)/x-delta)*mp.log(x)**2,10))
