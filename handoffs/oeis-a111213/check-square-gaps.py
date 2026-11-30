"""Cross-check the segmented sieve using Python's integer square root."""
from math import isqrt
from pathlib import Path
lines=[list(map(int,l.split())) for l in Path(__file__).with_name('square-gap-1e10.txt').read_text().splitlines()]
assert [r[1] for r in lines]==[1229,9592,78498,664579,5761455,50847534,455052511]
top=10**6
prime=bytearray([1])*(top+1)
prime[:2]=bytes(2)
for d in range(2,isqrt(top)+1):
    if prime[d]:
        prime[d*d::d]=bytes((top-d*d)//d+1)
for x,count,*quart in lines[:3]:
    got=[0]*4
    for p in range(2,x+1):
        if prime[p] and prime[2*isqrt(p)+1]:
            got[isqrt(16*p)-4*isqrt(p)]+=1
    assert sum(prime[:x+1])==count and got==quart
assert sum(lines[-1][2:])==77984108
print('All seven prime-count totals agree. All twelve small-range quartiles independently reproduced.')
