"""Exact Rouché certificate for the Luria–Delbrück threshold series.
Run with Python 3. For the analytic argument see threshold.md.
"""

if not __debug__:
    raise RuntimeError("Enable Python assertions")

from fractions import Fraction as F
from math import factorial

# P = sum of first six terms. Determine the exact common denominator.
from math import lcm
coeff = [F(0), F(1,2), F(1,12), F(1,12), F(7,360), F(23,720)]
D = lcm(*(x.denominator for x in coeff))
p = [int(D*x) for x in coeff]
L, J = 240, 10

# Compute the Taylor rectangle [0,L] x [0,J] of S(h,P(h)+u).
# Each term is a polynomial in u with polynomial coefficients in h.
def times_linear(A, a, b=1):
    # Multiply by D*(a+b*(P+u)), retaining the rectangle.
    B = [[0]*(L+1) for row in A]
    for j,row in enumerate(A):
        for i,v in enumerate(row):
            if v:
                B[j][i] += D*a*v
                if j<J:
                    B[j+1][i] += D*b*v
                for k in range(1,min(len(p),L+1-i)):
                    B[j][i+k] += b*p[k]*v
    return B

den = factorial(L+2)*D**(L+1)
A = [[0]*(L+1) for _ in range(J+1)]
A[0][0] = 1
S = [[0]*(L+1) for _ in A]
for n in range(L+1):
    # [h^n] S(h,g) before substituting g=P+u.
    # Even n: prod_{k=1}^n(g+k)*(n+2g)/(n+2)!
    # Odd n: -prod_{k=1}^n(g+k)/(n+1)!
    if n%2==0:
        B = times_linear(A,n,2)
        scale = den//(factorial(n+2)*D**(n+1))
    else:
        B = A
        scale = -den//(factorial(n+1)*D**n)
    for j,row in enumerate(B):
        for i in range(L+1-n):
            S[j][i+n] += scale*row[i]
    A = times_linear(A,n+1)
assert S[1][0]==den and all(x==0 for x in S[0][:6])

def norm(row,r):
    value = F(0)
    for c in reversed(row):
        value = value*r+abs(c)
    return value
r, m = F(19,20), F(1,10)
t = 1-norm(coeff,r)
assert t>m and norm(coeff,1)+m<1
# Q = reciprocal Taylor polynomial of the linear term, through h^12.
Q = [F(1)]
for k in range(1,13):
    Q.append(-sum(Q[k-i]*S[1][i] for i in range(1,k+1))/den)
err = []
for j,row in enumerate(S):
    product = [F(0)]*(L+len(Q))
    for k,q in enumerate(Q):
        for i,v in enumerate(row):
            product[k+i] += q*v
    if j==1:
        product[0] -= den
    err.append(norm(product,r)*m**j/den)
tail = norm(Q,r)*(r**(L+1)*(L+1+1/(1-r))+(m/t)**(J+1)/(1-r))
bounds = [F(x,1000) for x in (62,5,11,3)]
for name,value,bound in zip(["constant","linear","higher","tail"],
                            [err[0],err[1],sum(err[2:]),tail],bounds):
    assert value < bound
    print(name, "<", bound)
assert sum(bounds) < m

# Independent coefficient extraction using powers of g (no shift by P).
# C[n][j] = coefficient of h^n g^j in S(h,g).
N = 84
C = []
a = [1]
for n in range(N+1):
    if n%2:
        C.append([F(-v,factorial(n+1)) for v in a])
    else:
        C.append([F(n*x+2*y,factorial(n+2)) for x,y in zip(a+[0],[0]+a)])
    a = [(n+1)*x+y for x,y in zip(a+[0],[0]+a)]
# G[j][k] = coefficient of h^k in g(h)^j. For j>=2 the
# degree k terms depend only on degrees <k of g.
G = [[F(0)]*(N+1) for _ in range(N+1)]
G[0][0] = F(1)
for k in range(1,N+1):
    for j in range(2,k+1):
        G[j][k] = sum(G[1][i]*G[j-1][k-i] for i in range(1,k-j+2))
    G[1][k] = -sum(c*G[j][k-n] for n in range(1,k+1)
                   for j,c in enumerate(C[n]) if j<=k-n)
g = G[1]
assert g[:len(coeff)]==coeff
assert min(g[1:])>0
print("Positive coefficients through degree", N)
print("a_60 =",g[60])
# At any 0<h<=1/2 the absolute error beyond degree N is bounded
# by m*(h/r)^(N+1)/(1-h/r). Compare it with a_61*h^61.
h = F(1,2)
remainder = m*(h/r)**(N+1)/(1-h/r)
assert remainder < g[61]*h**61
upper = sum(g[k]*h**k for k in range(61,N+1))+remainder
assert upper < F(1,10**21)
print("For 0 < h <= 1/2 the degree-60 sum underestimates g by less than 1e-21.")
