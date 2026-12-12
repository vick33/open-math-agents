"""Symbolic review of the extension in note 3869."""
from sympy import symbols, Matrix, factor, expand, discriminant, cancel, diff, Poly,Rational
b,x,s,i,j,X,Y,h=symbols('b x s i j X Y h')
v=Matrix([[i*(2-i), i*b+2*j-2*i*j, j*(b-j)]])
def evalrow(row,p,q):
    return row.subs({i:p,j:q})
# Derive by applying the neutral generator symbolically on the entire count space.
z=(x+b-2*s)/(b-1)
neutral=i+s*j
G=Matrix.zeros(1,3)
gain=0
drift=0
for di,dj,rate in [(1,0,(2-i)*(i*x+j*s)),(-1,0,i*((2-i)*x+(b-j)*s)),
                   (0,1,(b-j)*(i+j*z)),(0,-1,j*(2-i+(b-j)*z))]:
    G+=rate*(v.subs({i:i+di,j:j+dj})-v)
    drift+=rate*(di+s*dj)
    if di+dj>0:gain+=rate*(di+s*dj)
assert cancel(drift)==0 and cancel(gain-(v*Matrix([x,s,s*z]))[0])==0
states=[(1,0),(0,1),(1,1)]
M=Matrix.vstack(*[evalrow(-G*(b-1),*t) for t in states]).applyfunc(cancel)
basis=Matrix.vstack(*[evalrow(v,*t) for t in states])
assert expand(basis.det()-2*(b-1))==0
assert all(cancel(t)==0 for t in v*basis.inv()*M+G*(b-1))
rhs=basis*Matrix([x,s,s*z])*(b-1)
w=2*basis.row(0)+b*basis.row(1)
lhs=Matrix.vstack(M.row_join(rhs), (2*w).row_join(Matrix([[(b+1)*(2+b*s)]]))).det()
a=b*s-2
d=b*(b-2)*s**2+b*(6-b)*s-6*b+4
e=-2*b**2*s**3+b*(4*b-3)*s**2-2*(b-1)**2*s
H=a*x**2+d*x+e
assert cancel(lhs-16*b*(s-1)*(b-1)**3*H)==0
q=2-2/(b*(b+1))
assert cancel(H.subs({s:q,x:q}))==0
print('generator, determinant and reference point pass')
F=Poly(discriminant(H,x).subs(s,1+h),h)
E,C,B,A,o=F.all_coeffs()
assert o==0
cubic=X**3+B*X**2+A*C*X+A**2*E
assert cancel(cubic.subs(X,A/h)-A**2*F.as_expr()/h**4)==0
assert cancel((A*(2*a*x+d))**2-A**2*F.as_expr().subs(h,s-1)-4*A**2*a*H)==0
disc=discriminant(cubic,X)
assert all(k<0 for k in Poly(disc.subs(b,b+3),b).all_coeffs())
print('discriminant',factor(disc))
px,py=-A,A*(4-6*b)
assert expand(cubic.subs(X,px)-py**2)==0
xx=cancel((diff(cubic,X).subs(X,px)/(2*py))**2-B-2*px)
u=9*X+3*B
assert expand(729*cubic-u**3-(81*A*C-27*B**2)*u-54*B**3+243*A*B*C-729*A**2*E)==0
J=cancel(xx*(3*b-2)**2)
assert (81*J-16).subs(b,Rational(2,3))==0
assert (9*xx+3*B).subs(b,6).is_integer==False
print('X(2P)',factor(xx),'exception b=6',cancel((9*xx+3*B).subs(b,6)))
print('symbolic checks passed')

