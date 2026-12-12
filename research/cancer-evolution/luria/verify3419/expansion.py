"""Check the first three singular terms and the transfer algebra symbolically."""
from sympy import symbols,exp,log,series,expand,simplify,pi,gamma,diff,EulerGamma,I,im
a,v,p,t,z,u=symbols('a v p t z u',real=True)
h=a*v+a**2*v**2+(a**3+a**4)*v**3
res=h-v*(a-log(2-exp(a*h)))
assert simplify(series(res,v,0,4).removeO())==0
d1,d2,d3=symbols('d1 d2 d3',real=True)
jump=-sum(d*v**k for k,d in enumerate([d1,d2,d3],1))
asym=series(jump.subs(v,t/(1+I*pi*t)),t,0,5).removeO().expand()
assert simplify(im(asym)/pi-(d1*t**2+2*d2*t**3+(3*d3-pi**2*d1)*t**4))==0
trans=series((im(asym)/pi).subs(t,t/(1-u*t)),t,0,5).removeO().expand()
m=[diff(gamma(1+z),z,k).subs(z,0) for k in range(3)]
avg=sum(trans.coeff(u,k)*m[k] for k in range(3))
assert simplify(avg-(d1*t**2+2*(d2-EulerGamma*d1)*t**3+
                     (3*d3-6*EulerGamma*d2+(3*EulerGamma**2-pi**2/2)*d1)*t**4))==0
for name,f in [('g',z/2),('log A',log(z)),('C_p',1-z**(-p)),('A^p',z**p)]:
    f1,f2,f3=[diff(f,z,j).subs(z,2) for j in (1,2,3)]
    ds=[2*f1*a,2*(f1-f2)*a**2,2*f1*(a**3+a**4)-4*f2*a**3+4*f3*a**3/3]
    test=series(f.subs(z,2)-f.subs(z,2*(1-h)),v,0,4).removeO()
    assert simplify(test-sum(c*v**k for k,c in enumerate(ds,1)))==0
    print(name,[d.factor() for d in ds])
print('All identities passed')
