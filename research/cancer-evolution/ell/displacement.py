"""Audit the analytic displacement formula against the table of candidate 3434.
Use with the exact archived run.py. Only its data literal is read.
"""
from pathlib import Path
import ast,base64,lzma,json,hashlib
import sympy as sp
source=Path(__file__).with_name('run.py').read_bytes()
assert hashlib.sha256(source).hexdigest()=='740e08fb7089f952bdad0805c5abe7582b23274da3699e275bd7893101bf0f3c'
node=next(n for n in ast.parse(source).body if isinstance(n,ast.Assign) and getattr(n.targets[0],'id',None)=='TABLE')
D,rows=json.loads(lzma.decompress(base64.b85decode(''.join(ast.literal_eval(node.value).split()))))
s=sp.Symbol('s')
def poly(z):
    return sum(c*s**i for i,c in enumerate(z))
d=poly(D)
# Direct singleton average. At a core singleton m=h=1, tips both zero.
# At a tip singleton m=h=0, tips 1 and 0, with multiplicity ratio x.
co=[0]*7
for e,u,v,a,b,z in rows:
    if a==b==0:co[e]+=poly(z)
    if a==1 and b==0 and u==v==0:co[e+1]+=poly(z)
assert co[0]==co[1]==d
M=3*s/((1+s)*(1+4*s)*(3+4*s))
f=-s*(675+10287*s+67294*s**2+222940*s**3+384408*s**4+327744*s**5+108864*s**6)
h=3*(1+s)*(1+6*s)*(5+6*s)*(1+2*s)**2*(1+4*s)**2*(3+4*s)**2
assert sp.expand(co[2]*(1+4*s)*(3+4*s)-3*s*d)==0
assert sp.expand((co[3]-co[2])*h-(1+s)*d*f)==0
B=f/h
C=sp.cancel((co[4]-co[3]+co[2])/((1+s)*d))
F=32*s**3+32*s**2-3
rem=sp.rem(sp.diff(f,s)*h-f*sp.diff(h,s),F,s)
print('B identity passed. Remainder',rem)
assert sp.expand(64*rem+8*73165221*s**2+32*23254263*s+202044915)==0
def reduce_field(x):
    a,b=sp.fraction(sp.cancel(x))
    return sp.rem(a*sp.invert(b,F,s),F,s)
M2=reduce_field(sp.diff(M,s,2))
M3=reduce_field(sp.diff(M,s,3))
B1=reduce_field(sp.diff(B,s))
B2=reduce_field(sp.diff(B,s,2))
C1=reduce_field(sp.diff(C,s))
c1=reduce_field(-B1/M2)
c2=reduce_field(-(M3*c1**2/2+B2*c1+C1)/M2)
assert reduce_field(M2*c1+B1)==0
assert reduce_field(M2*c2+M3*c1**2/2+B2*c1+C1)==0
print('c1 =',c1)
print('c2 =',c2)
lo,hi=sp.Rational(27,100),sp.Rational(28,100)
for _ in range(70):
    m=(lo+hi)/2
    if F.subs(s,m)>0:hi=m
    else:lo=m
def enclose(p):
    terms=[sp.Poly(p,s).nth(i) for i in range(3)]
    bounds=[sorted([v*lo**i,v*hi**i]) for i,v in enumerate(terms)]
    return tuple(map(sum,zip(*bounds)))
for p in (s,c1,c2):
    a,b=enclose(p)
    print(sp.floor(a*10**12),sp.ceiling(b*10**12),'units of 10^-12')
# Third correction from the order-five table and the weighted-norm estimate.
H=sp.cancel((co[5]-co[4]+co[3]-co[2])/((1+s)*d))
M4=reduce_field(sp.diff(M,s,4))
B3=reduce_field(sp.diff(B,s,3))
C2=reduce_field(sp.diff(C,s,2))
H1=reduce_field(sp.diff(H,s))
c3=reduce_field(-(M3*c1*c2+M4*c1**3/6+B2*c2+B3*c1**2/2+C2*c1+H1)/M2)
print('c3 =',c3)
a,b=enclose(c3)
print(sp.floor(a*10**12),sp.ceiling(b*10**12),'units of 10^-12')
# Peak height through x^5. The c2 terms cancel by stationarity.
height=[reduce_field(M),reduce_field(B),reduce_field(C+M2*c1**2/2+B1*c1),
        reduce_field(H+M3*c1**3/6+B2*c1**2/2+C1*c1)]
for j,v in enumerate(height,2):
    a,b=enclose(v)
    print('height x^%d'%j,sp.floor(a*10**12),sp.ceiling(b*10**12),'units of 10^-12')
