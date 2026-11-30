"""Certify a uniform Fourier L1 contraction for two decimal digits.
The two carry branches take their own separate supremum.

Build with a system compiler:
    cc -O3 -fPIC -shared digit_block.c -lm -o digit_block.so
Run:
    python3 verify_digit_block.py
Only the Python standard library is required.
"""
from pathlib import Path
from fractions import Fraction as Q
import ctypes as C
from math import factorial

here=Path(__file__).resolve().parent
S=10**6
N=6400

def atan_bound(x, depth):
    total=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(depth))
    nxt=(-1)**depth*x**(2*depth+1)/(2*depth+1)
    return min(total,total+nxt),max(total,total+nxt)

a,b=atan_bound(Q(1,5),10)
c,d=atan_bound(Q(1,239),5)
pi_lo,pi_hi=16*a-4*d,16*b-4*c
assert Q(355,113)-Q(1,10**6) < pi_lo < pi_hi < Q(355,113)
# Machin's identity makes these rational bounds for pi.
# First-quadrant argument error is less than 1/(2*10^6).
cosq=[]
sinq=[]
for j in range(N//4+1):
    x=Q(710*j,113*N)
    zcos=sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(10))
    zsin=sum((-1)**k*x**(2*k+1)/factorial(2*k+1) for k in range(10))
    assert x**20/factorial(20)<Q(1,10**8)
    cosq.append(round(zcos*S));sinq.append(round(zsin*S))
ct=(C.c_int32*N)()
st=(C.c_int32*N)()
for j in range(N):
    q,r=divmod(j,N//4)
    c,s=cosq[r],sinq[r]
    ct[j],st[j]=((c,s),(-s,c),(-c,-s),(s,-c))[q]
# Each grid root has coordinate error <2/S (argument, series, rounding).
lib=C.CDLL(str(here/'digit_block.so'))
lib.verify_blocks.argtypes=[C.POINTER(C.c_int32)]*3
lib.verify_blocks.restype=C.c_uint64
arg=(C.c_int32*3)()
num=lib.verify_blocks(ct,st,arg)
mesh=Q(num,100*S)
# The aggregate error of the two normalized DFT norms is < 1/500.
# Actual complex grid-root errors are <3/S. A product costs <7/S.
# For each frequency the two supports contain 100 samples in total.
# Truncating two coordinates adds <2/S per support. Thus
# 100*(100*7/S+4/S)/100 < 1/500.
print('separated grid supremum',float(mesh+Q(1,500)))
assert mesh+Q(1,500)<9
# Both coordinate derivatives cost at most 10*pi*sqrt(2)<45.
# A nearest grid point on the torus is at most 1/128 away per coordinate.
bound=Q(9)+Q(45,64)
assert bound<Q(39,4)<10
print('mesh numerator',num,'over',100*S,'maximizing block h',arg[0])
print('mesh upper bound',float(mesh+Q(1,500)))
print('global upper bound',bound,'< 39/4 < 10')
