"""Recompute the nontrivial order-five witness identities in integer i,j coordinates."""
from pathlib import Path
from collections import defaultdict
from math import comb
from itertools import product
import ast,base64,lzma,json,hashlib
source=Path(__file__).with_name('run.py').read_bytes()
assert hashlib.sha256(source).hexdigest()=='740e08fb7089f952bdad0805c5abe7582b23274da3699e275bd7893101bf0f3c'
node=next(n for n in ast.parse(source).body if isinstance(n,ast.Assign) and getattr(n.targets[0],'id',None)=='TABLE')
D,rows=json.loads(lzma.decompress(base64.b85decode(''.join(ast.literal_eval(node.value).split()))))
assert min(D)>0 and len(D)==61
P=defaultdict(list)
for e,u,v,a,b,z in rows:
    assert min(u,v)>=0 and u+v<=e<=5 and len(z)<=61 and not any(z[:u+v])
    assert (a,b) in [(0,0),(1,0),(1,1)]
    if a==b:assert v%2==0
    P[a,b].append((e,u,v,z))
    if a!=b:P[b,a].append((e,u,v,[(-1)**v*q for q in z]))
def value(i,j,a,b):
    v=[[0]*62 for _ in range(6)]
    for e,u,w,z in P[a,b]:
        m=(i+j)**u*(i-j)**w
        if m:
            for t,x in enumerate(z):v[e][t]+=x*m
    return v
from functools import cache
value=cache(value)
def check(i,j,a,b):
    R=[[0]*62 for _ in range(8)]
    def emit(target,poly,up):
        for y,sgn,r in [(target,1,not up),((i,j,a,b),-1,up)]:
            v=value(*y)
            for k,coef in enumerate(poly):
                if not coef:continue
                for d,row in enumerate(v):
                    dest=R[k+d]
                    for t,z in enumerate(row[:61]):
                        dest[t]+=coef*sgn*z
                        if r:dest[t+1]+=coef*sgn*z
    m=i+j
    for axis,(l,t,o) in enumerate(((i,a,b),(j,b,a))):
        def step(s):
            return (i+s,j,a,b) if not axis else (i,j+s,a,b)
        emit(step(1),[m+2*t,m-l*(m+2*t),-l*m],True)
        emit(step(-1),[2*l,l*(4-2*t-m),-l*m],False)
        other=(i,j,a,1-b) if axis else (i,j,1-a,b)
        if t==0:emit(other,[0,l+2*o,l],True)
        else:emit(other,[1,3-2*o-l,-l],False)
    assert not any(map(any,R[:6]))
    return R[6:]
# Each residual has total degree <=7 in i,j. Its mixed forward differences
# of order d at the origin must be zero through s^(max(d,1)-1).
for a,b in product(range(2),repeat=2):
    vals={(i,j):check(i,j,a,b) for i in range(8) for j in range(8-i)}
    for l,h in vals:
        for k in range(2):
            for t in range(62 if l+h==7 else max(l+h,1)):
                assert sum((-1)**(l+h-i-j)*comb(l,i)*comb(h,j)*vals[i,j][k][t]
                           for i in range(l+1) for j in range(h+1))==0
    print(a,b,len(vals),'grid nodes, all drift identities passed')
# Include absent table entries in the neutral constant/linear checks.
def coeff(z):
    z=(z+[0]*3)[:3]
    return z[0],z[1]*D[0]-z[0]*D[1],z[2]*D[0]**2-z[1]*D[0]*D[1]+z[0]*(D[1]**2-D[0]*D[2])
Z={(a,b,e,u,v):z for (a,b),rows in P.items() for e,u,v,z in rows}
assert len(Z)==sum(map(len,P.values()))
get=lambda a,b,e,u,v:coeff(Z.get((a,b,e,u,v),[]))
U=D[0]**2
for e in range(6):
    C=get(0,0,e,1,0)[1]
    T=get(1,0,e,0,0)[1]
    for a,b,u,v in product(range(2),range(2),range(6),range(6)):
        const,lin,_=get(a,b,e,u,v)
        assert const==int(e==u==v==0)*D[0]
        assert lin==(C if (u,v)==(1,0) else (a+b)*T if u+v==0 else 0)
    assert T-(e==0)*U+(get(1,0,e-1,0,0)[1] if e else 0)-(e==1)*U==2*(C-(e==0)*U)
assert sum(2**e*get(1,1,e,e,0)[2] for e in range(6))==0
print('Full support, neutral derivatives and full-state cancellation passed')
