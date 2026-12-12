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
C=(co[4]-co[3]+co[2],(1+s)*d)
F=32*s**3+32*s**2-3
rem=sp.rem(sp.diff(f,s)*h-f*sp.diff(h,s),F,s)
print('B identity passed. Remainder',rem)
assert sp.expand(64*rem+8*73165221*s**2+32*23254263*s+202044915)==0
def reduce_field(x):
    a,b=sp.fraction(sp.cancel(x))
    return sp.rem(a*sp.invert(b,F,s),F,s)
def jet(a,b,n):
    # Taylor coefficients of a(s+t)/b(s+t) in the cubic field.
    def terms(y):
        y=sp.Poly(y,s)
        z=[]
        for i in range(n+1):
            z.append(sp.rem(y.as_expr(),F,s)/sp.factorial(i))
            y=y.diff()
        return z
    p,q=terms(a),terms(b)
    result=[]
    inv=sp.invert(q[0],F,s)
    for i in range(n+1):
        v=p[i]-sum(q[j]*result[i-j] for j in range(1,i+1))
        result.append(sp.rem(v*inv,F,s))
    return result
H=(co[5]-co[4]+co[3]-co[2],(1+s)*d)
m=jet(*sp.fraction(M),4)
b=jet(f,h,3)
c=jet(*C,2)
g=jet(*H,1)
assert m[1]==0
c1=reduce_field(-b[1]/(2*m[2]))
c2=reduce_field(-(3*m[3]*c1**2+2*b[2]*c1+c[1])/(2*m[2]))
c3=reduce_field(-(6*m[3]*c1*c2+4*m[4]*c1**3+2*b[2]*c2+3*b[3]*c1**2+2*c[2]*c1+g[1])/(2*m[2]))
hgt=[m[0],b[0],reduce_field(c[0]+m[2]*c1**2+b[1]*c1),reduce_field(g[0]+m[3]*c1**3+b[2]*c1**2+c[1]*c1)]
lo,hi=sp.Rational(27,100),sp.Rational(28,100)
for _ in range(90):
    md=(lo+hi)/2
    if F.subs(s,md)>0:hi=md
    else:lo=md
def enclose(p):
    terms=[sp.Poly(p,s).nth(i) for i in range(3)]
    bounds=[sorted([v*lo**i,v*hi**i]) for i,v in enumerate(terms)]
    return tuple(map(sum,zip(*bounds)))
for name,v in zip(['s','c1','c2','c3','height2','height3','height4','height5'],[s,c1,c2,c3]+hgt):
    a0,b0=enclose(v)
    print(name,sp.floor(a0*10**12),sp.ceiling(b0*10**12),'units of 10^-12')
    if name.startswith('c'):print(v)
