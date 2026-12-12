"""Recheck threshold disks with Arb, and certify alternating first differences."""
from flint import acb,arb,ctx
from fractions import Fraction as Q
import hashlib,runpy
from pathlib import Path
from collections import defaultdict, Counter
ctx.prec=144
file=Path(__file__).with_name('collar.py')
c=runpy.run_path(str(file))
c['mesh']()
S=2**70
R=5*S//4
T=S//65536
L=5*S//8
tiles=c['tiles']
a=lambda i:arb(i)/S
def rouche(t):
    z=acb(a(t.x+t.d//2),a(t.y+t.d//2))
    center=acb(a(t.g.x),a(t.g.y))
    delta=a(t.d)/arb(2).sqrt()
    u,v=1-z,1+z
    l,m=u.log(),v.log()
    A,B=((1-center)*l).exp(),(-center*m).exp()
    const=abs(A+B-2+z)+delta*abs(1-(1-center)*A/u-center*B/v)
    slope=abs(l*A+m*B)
    terms=[]
    for base,h,k,P in ((u,l,1-center,A),(v,m,-center,B)):
        q=delta/abs(base)
        assert q<arb(1)/4
        terms.append((q,abs(h),abs(k),abs(P)))
    def good(r):
        err=const
        for q,H,K,V in terms:
            # use the full logarithm majorant and exponential instead of rational tails
            w=r*H-(K+r)*(1-q).log()
            err+=V*(w.exp()-1-r*H-K*q)
        return slope*r>err
    assert good(a(t.large)) and good(a(t.small)) and 0<t.small<t.large
    assert abs(center)>a(t.large) and abs(center)+a(t.small)<2
    assert abs(center)-a(t.small)>arb(1)/12
    radius=t.small
    if not t.y and t.x+t.d<=-S:
        while good(a(radius//2)):radius//=2
    return center,radius

disks=[rouche(t) for t in tiles]
print('Arb disk checks',len(disks))
# Verify coverage by an independent x sweep. Adjacent vertical and
# horizontal intervals give the analytic gluing tests.
boxes=[(t.x,t.x+t.d,t.y,t.y+t.d) for t in tiles]+[(-L,L,0,L),(S-T,S+T,0,T),(-S-T,-S+T,0,T)]
types=len(tiles)
seams=set()
for axis in (0,1):
    events=defaultdict(list)
    for i,(l,r,b,t) in enumerate(boxes):
        if axis:l,r,b,t=b,t,l,r
        events[l].append((i,b,t,1))
        events[r].append((i,b,t,-1))
    low,high=((-R,R) if axis else (0,R))
    keys=sorted(events)
    assert (keys[0],keys[-1])==((0,R) if axis else (-R,R))
    active=set()
    for x in keys:
        for i,b,t,sign in events[x]:
            if sign>0:active.add((b,t,i))
            else:active.remove((b,t,i))
        if x==keys[-1]:assert not active;break
        end=low
        prev=None
        for b,t,i in sorted(active):
            assert b==end<t
            if prev!=None:seams.add(tuple(sorted((prev,i))))
            prev=i
            end=t
        assert end==high
counts=Counter()
seed=0
for i,j in seams:
    assert i<types
    ci=disks[i][0]
    ri=a(tiles[i].small)
    counts[max(j-types,-1)]+=1
    if j<types:
        cj=disks[j][0]
        dist=abs(ci-cj)
        assert dist+ri<a(tiles[j].large) or dist+a(tiles[j].small)<a(tiles[i].large)
    elif j==types:
        if tiles[i].x==L and tiles[i].y==0:
            z=arb(5)/8
            P=z/2+z**2/12+z**3/12+7*z**4/360+23*z**5/720
            assert abs(ci-P)+ri<arb(1)/10
            seed+=1
    elif j==types+1:
        assert abs(ci-1)+ri<arb(1)/10
    else:
        assert abs(ci-1+arb(3).log()/arb(2).log())+ri<arb(1)/50
assert seed==1
print('Distinct seams',counts)
p=arb(400328543805727893)/10**18+arb(0,1)/10**18
pos=[];neg=[]
for (w,r),t in zip(disks,tiles):
    if t.y or -S<=t.x<S:continue
    v=w if t.x>=S else -w
    assert v.real>a(r)
    rr=- (1-a(r)/abs(v)).log()
    mid=v.log()
    spread=abs(mid)*(arb(2)/10**18)+arb('0.401')*rr
    pr=(-p*mid).exp()
    rad=abs(pr)*(spread.exp()-1)
    bound=-pr.imag+arb(0,rad.upper())
    j=w.imag+arb(0,a(r))
    if t.x>=S:pos.append((t.x-S,t.x+t.d-S,j,bound))
    else:neg.append((-S-t.x-t.d,-S-t.x,j,bound))
for lst in (pos,neg):
    edge=T
    for l,r,*_ in sorted(lst):
        assert l==edge<r
        edge=r
    assert edge==R-S
mins=[arb(1)]*6
def test(i,x,b):
    assert x>arb(b),(i,x)
    if x.lower()<mins[i]:mins[i]=x.lower()
for l,r,j,b in pos:
    for m,n,k,d in neg:
        u,v=max(l,m),min(r,n)
        if u>=v:continue
        test(0,j-abs(k),'0.01')
        if u<S//8:test(1,b-abs(d),'0')
        if v>S//8:test(2,b-abs(d),'-0.02')
        if 50*u<S and 100*v>S:test(3,b-abs(d),'0.005')
        test(4,(2+a(u))*k-a(v)*j,'0')
        if 50*u<S and 100*v>S:test(5,(2+a(u))*k-a(v)*j,'0.02')
print('Certified lower endpoints',*[str(x) for x in mins],sep='\n')
