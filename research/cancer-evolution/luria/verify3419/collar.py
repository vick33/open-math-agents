"""Exact disk certificate for analytic continuation of the threshold.

Python 3.9+, standard library. Floating point is used only to propose centers.
All proof decisions are made using integers with directed error bounds.
"""
from math import isqrt, factorial
from cmath import exp, log
from collections import Counter, defaultdict
from typing import NamedTuple

if not __debug__:
    raise RuntimeError("Enable assertions")

S=1<<70
def up(n,d):
    assert n>=0 and d>0
    return (n+d-1)//d
def mul(a,b):
    return up(a*b,S)
def ratio(a,b):
    return up(a*S,b)

class Ball:
    __slots__=('x','y','r','norm')
    def __init__(self,x,y=0,r=0):
        assert type(x) is int and type(y) is int and type(r) is int and r>=0
        self.x,self.y,self.r=x,y,r
        self.norm=isqrt(x*x+y*y)
    @property
    def lo(self):
        return max(0,self.norm-self.r)
    @property
    def hi(self):
        return self.norm+1+self.r
    def __add__(a,b):
        return Ball(a.x+b.x,a.y+b.y,a.r+b.r)
    def __sub__(a,b):
        return Ball(a.x-b.x,a.y-b.y,a.r+b.r)
    def __mul__(a,b):
        e=up((a.norm+1)*b.r+(b.norm+1)*a.r+a.r*b.r,S)+2
        return Ball((a.x*b.x-a.y*b.y)//S,(a.x*b.y+a.y*b.x)//S,e)
    def div(a,n):
        return Ball(a.x//n,a.y//n,up(a.r,n)+2)
    def inv(a):
        assert a.r==0 and a.lo>0
        q=a.x*a.x+a.y*a.y
        return Ball(a.x*S*S//q,-a.y*S*S//q,2)
    def approx(a):
        return complex(a.x/S,a.y/S)

one=Ball(S)
two=Ball(2*S)
assert 2*S < factorial(22)*2**22
def exponential(z):
    assert z.hi<=32*S
    a=z.div(64)
    y=one
    for j in range(21,0,-1):
        y=one+(y*a).div(j)
    y=Ball(y.x,y.y,y.r+1)
    for _ in range(6):
        y=y*y
    return y

def propose(c):
    return Ball(round(S*c.real),round(S*c.imag))

def logarithm(z):
    assert z.r==0 and z.lo>0
    l=propose(log(z.approx()))
    err=(exponential(l)-z).hi
    # log(z/exp(l)) = -log(1+(exp(l)-z)/z).
    rad=ratio(err,z.lo-err)
    assert (abs(l.y)+rad)*10**9 < 3141592653*S
    return Ball(l.x,l.y,rad)

def root(z):
    # An untrusted Newton guess. Reject the trivial solution in the disk test.
    l,m=log(1-z),log(1+z)
    if abs(1-z)<.55:
        g=1+.6931471805599453/l
    elif abs(1+z)<.55:
        g=-.585
    else:
        g=z/2+z*z/12+z**3/12
    for _ in range(18):
        a,b=exp((1-g)*l),exp(-g*m)
        step=(a+b-2+z)/(l*a+m*b)
        g+=step
        if abs(step)<1.e-14:
            break
    return propose(g)

def rem(A,alpha,L,q,r):
    # q >= |dz/base|, r >= |dw|. Return the nonlinear remainder.
    t=up(q*q,2*(S-q))
    e=mul(r,q)+mul(alpha+r,t)
    x=mul(r,L)+mul(alpha,q)+e
    if x>=2*S:
        return 1000*S
    return mul(A,e+up(3*x*x,2*(3*S-x)))

class Tile(NamedTuple):
    x:int
    y:int
    d:int
    g:Ball
    small:int
    large:int

# All rectangles are closed. Each tile owns the germ on its upper side
# when it touches a real cut.
def certify(x,y,d):
    z=Ball(x+d//2,y+d//2)
    delta=up(71*d,100)
    u,v=one-z,one+z
    p,q=ratio(delta,u.lo),ratio(delta,v.lo)
    if max(p,q)*4>S:
        return None
    c=root(z.approx())
    if c.lo*6<S or c.hi>2*S:
        return None
    l,m=logarithm(u),logarithm(v)
    a,b=exponential((one-c)*l),exponential((Ball(0)-c)*m)
    F=(a+b-two+z).hi
    D=(a*l+b*m).lo
    H=(one-(one-c)*a*u.inv()-c*b*v.inv()).hi
    const=F+mul(H,delta)
    def ok(r):
        err=const+rem(a.hi,(one-c).hi,l.hi,p,r)+rem(b.hi,c.hi,m.hi,q,r)
        return S*err < D*r
    cut=y==0 and (x>=S or x+d<=-S)
    for j in range(8):
        large=S//(4*2**j)
        if large>=c.lo or not ok(large):
            continue
        small=large//3
        if cut or min(u.lo,v.lo)<8*T:
            small=min(small,S//400)
        if ok(small) and c.hi+small<2*S:
            return Tile(x,y,d,c,small,large)
    return None

T=S//65536
R=5*S//4
CORE=5*S//8
tiles=[]
def subdivide(x,y,d):
    if y+d<=CORE and x>=-CORE and x+d<=CORE:
        return
    if y==0 and d==T and (abs(x)==S or abs(x+d)==S):
        return
    assert d>S//(1<<35), (x/S,y/S,d/S,root(complex((x+d/2)/S,(y+d/2)/S)).approx())
    t=certify(x,y,d)
    if t is not None:
        tiles.append(t)
        return
    h=d//2
    assert d==2*h
    for dx in (0,h):
        for dy in (0,h):
            subdivide(x+dx,y+dy,h)

def mesh():
    # Initial grid contains x = ±1 and all sides of the core.
    for i in range(-10,10):
        for j in range(10):
            subdivide(i*S//8,j*S//8,S//8)
    area=sum(t.d*t.d for t in tiles)+2*CORE**2+4*T**2
    assert area==2*R*R
    print(len(tiles),'tiles. Smallest side = 2^',min(t.d for t in tiles).bit_length()-S.bit_length(),flush=True)

def match_mesh():
    vertical=defaultdict(list)
    horizontal=defaultdict(list)
    def box(x,y,w,h,id):
        vertical[x].append((y,y+h,1,id))
        vertical[x+w].append((y,y+h,-1,id))
        horizontal[y].append((x,x+w,1,id))
        horizontal[y+h].append((x,x+w,-1,id))

    for i,t in enumerate(tiles):
        box(t.x,t.y,t.d,t.d,i)
    box(-CORE,0,2*CORE,CORE,-1)
    box(S-T,0,2*T,T,-2)
    box(-S-T,0,2*T,T,-3)
    matches=Counter()
    seam=0
    for edges,ext in [(vertical,(-R,R)),(horizontal,(0,R))]:
        for line,segments in edges.items():
            if line in ext:
                continue
            for a,b,side,i in segments:
                length=0
                for c,d,other,j in segments:
                    if side==other or max(a,c)>=min(b,d):
                        continue
                    length+=min(b,d)-max(a,c)
                    if i<j:
                        continue
                    assert i>=0
                    u=tiles[i]
                    if j>=0:
                        v=tiles[j]
                        dist=(u.g-v.g).hi
                        assert (dist+u.small<v.large or dist+v.small<u.large), (i,j,dist/S,u,v)
                        matches['regular']+=1
                    elif j==-1:
                        # The surrounding branch is continuous all around the core.
                        # One common root fixes its identity along the entire seam.
                        if edges is vertical and line==CORE and max(a,c)==0:
                            P=sum(k*(5**n)*(8**(5-n)) for n,k in enumerate([0,360,60,60,14,23]))
                            approx=Ball(P*S//(720*8**5),0,1)
                            assert 10*((u.g-approx).hi+u.small)<S
                            seam+=1
                        matches['core']+=1
                    elif j==-2:
                        assert 10*((u.g-one).hi+u.small)<S,(i,u.g.approx(),u.small/S)
                        matches['plus']+=1
                    else:
                        assert j==-3
                        # -a=1-log(3)/log(2) is between -.586 and -.584.
                        neg=Ball(-585*S//1000,0,up(S,1000)+1)
                        assert 50*((u.g-neg).hi+u.small)<S,(i,u.g.approx(),u.small/S)
                        matches['minus']+=1
                assert length==b-a
    assert seam==1
    print('Matched sides',dict(matches))

def cut_test():
    p=[(t.x-S,t.x+t.d-S,t) for t in tiles if t.y==0 and t.x>=S]
    m=[(-S-t.x-t.d,-S-t.x,t) for t in tiles if t.y==0 and t.x+t.d<=-S]
    length=0
    lowest=S
    for a,b,u in p:
        for c,d,v in m:
            if max(a,c)>=min(b,d):
                continue
            assert max(a,c)>=T and min(b,d)<=R-S
            diff=u.g.y-u.small-abs(v.g.y)-v.small
            assert 100*diff>S,(a/S,b/S,diff/S)
            length+=min(b,d)-max(a,c)
            lowest=min(lowest,diff)
    assert length==R-S-T
    print('Cut difference in imaginary parts exceeds', (100000*lowest)//S, '/ 100000')
    # Uniform coefficient comparison from n=61 onward.
    assert 125**61*100 > 120000*102**62

def constants():
    from fractions import Fraction as Q
    def ex(a):
        # First 81 terms, then successive ratios at most a/82.
        assert 0<=a<=12
        x=val=Q(1)
        for k in range(1,81):
            x=x*a/k
            val+=x
        return val,val+x*a/81/(1-a/82)
    def atan(t):
        terms=[(-1)**j*t**(2*j+1)/(2*j+1) for j in range(16)]
        return sum(terms),sum(terms[:-1])
    a,b=atan(Q(1,5))
    c,d=atan(Q(1,239))
    assert Q(3141592653,10**9)<16*a-4*d<16*b-4*c<Q(22,7)
    def ln(x):
        t=Q(x-1,x+1)
        s=2*sum(t**(2*j+1)/(2*j+1) for j in range(32))
        return s,s+2*t**65/(65*(1-t*t))
    l,u=ln(2)
    a,b=ln(3)
    assert Q('.693')<l<u<Q('.694')
    assert Q('1.584')<a/u<b/l<Q('1.586')
    assert Q(1,20000)*ex(Q(10))[0]>1 and 16*u<Q('11.11')
    assert Q(1,2)*(ex(Q('.07'))[1]-1)+Q(1,20000)<Q('.04')
    assert ex(Q('.6'))[1]*Q('.54')<1
    assert ex(Q('.02')*Q(22,7))[1]<Q('1.07')
    assert Q('.013')*ex(Q('4.4'))[0]>1
    assert Q('.00375')*ex(Q('5.6'))[0]>1
    print('Elementary constants checked')

if __name__=='__main__':
    constants()
    mesh()
    match_mesh()
    cut_test()
