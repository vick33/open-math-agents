"""Audit the precision budget in the full scanner for orders 2 through 11."""
from math import isqrt, lcm

for prime in (1000003,1000000007):
    assert all(prime % k for k in range(2,isqrt(prime)+1))
    assert prime**2+prime < 2**63
    assert (prime-1)+prime < 2**31
M=2520
assert M==lcm(*range(1,11))
for i in range(1,11):
    for j in range(1,11):
        if i==j==1:continue
        den=2*i*j-i-j
        w=((i+j)*(1<<30)+den-1)//den
        assert w<=3*(1<<30) and 0<=w*den-(i+j)*(1<<30)<den
assert 2*(10*M)**2<2**31
assert 3*(1<<30)*(11*M)**2<2**63
assert 4*M*M<2**31
# Crude polynomial coefficient and bordered-minor bounds.
assert (11**2+11)*(2*11*M)**2046*2**2056<2**35000
assert (4*55*M*M+110*M)*(4*11*M+1)**55<2**1000
print("Integer limits, prime fields, determinant and witness bounds passed.")
