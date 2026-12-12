"""Exact polynomial certificate for an equitable two-cell exclusion."""
from sympy import symbols, Poly, cancel, expand, factor

p,q,k,l,X,Y,a,b = symbols('p q k l X Y a b')
u,v = 1/p,1/q
x,y = 1-k*(u-v),1+l*(u-v)
# N times the r^(-2) Moran gap coefficient per cross edge.
C = (-x**2+(p-k)*u*x*(x-u)/(1-u))/k
C += (-y**2+(q-l)*v*y*(y-v)/(1-v))/l
C += (u+v)*(2*x*y-u*x-v*y)/(2-u-v)
short = -u*x*(x-v)/(1-u)-v*y*(y-u)/(1-v)
short += (u+v)*(2*x*y-u*x-v*y)/(2-u-v)
assert cancel(C-short) == 0
F = cancel(-short*(p-1)*(q-1)*(2*p*q-p-q)/(u-v)**2)
T = expand(F.subs({p:k+X,q:l+Y}).subs({k:1+Y+a,l:1+X+b}))
P = Poly(T,X,Y,a,b,domain='ZZ')
assert len(P.terms()) == 92 and min(P.coeffs()) == 1
assert P.total_degree() == 5
assert P.coeff_monomial(X**2) == P.coeff_monomial(Y**2) == 1
assert expand(T.subs({X:0,Y:0})-a*b*(a+b+2)*(2*a*b+a+b)) == 0
print('Terms:',len(P.terms()),'minimum:',min(P.coeffs()),'degree:',P.total_degree())
print('No internal edges:',factor(T.subs({X:0,Y:0})))
print('Certificate:',P.as_expr())
