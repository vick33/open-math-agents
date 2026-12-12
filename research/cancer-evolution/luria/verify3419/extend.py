"""Inverse-power cutoff for the mode-threshold series, standard library only.
Pass the two Python files of the earlier certificate as the arguments.
"""
from fractions import Fraction as Q
import runpy
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

def f(x):
    return 7*x**4 - 770*x**3 + 13853*x**2 - 64834*x + 23784

lo=Q(400328543805727893,10**18)
hi=lo+Q(1,10**18)
assert Q(2,5)<lo<hi<Q(401,1000)
assert f(lo)>0>f(hi)

def finite(g):
    A=[2*x for x in g[1:]]
    assert A[0]==1 and min(A)>0
    # Prove the two polynomial identities exactly. The degrees are at
    # most three and five respectively, so six test points suffice.
    for p in range(6):
        c=[Q(0)]
        for n in range(1,6):
            c.append(p*A[n]-sum(Q(i+p*(n-i),n)*c[i]*A[n-i] for i in range(1,n)))
        assert c[5]==p*f(p)/Q(6531840)
        assert c[3]==p*(5*p*p-165*p+82)/Q(6480)
        assert c[2]==p*(11-p)/Q(72)
    # Directed rounding to a common grid at each order. Do not use a
    # rounded value of the algebraic cutoff for the fifth coefficient.
    scale=10**30
    lb=[Q(0)]
    ub=[Q(0)]
    for n in range(1,80):
        if n==5:
            lb.append(Q(0))
            ub.append(Q(0))
            continue
        L=lo*A[n]-sum((i+hi*(n-i))*ub[i]*A[n-i]/n for i in range(1,n))
        U=hi*A[n]-sum((i+lo*(n-i))*lb[i]*A[n-i]/n for i in range(1,n))
        lb.append(Q((L*scale)//1,scale))
        ub.append(-Q((-U*scale)//1,scale))
        assert 0<lb[n]<=ub[n], (n,lb[n],ub[n])
    print("Orders 1..79 positive except exactly zero at 5. Lowest positive lower bound:",min(x for x in lb if x>0))

def jumps(c):
    S=c['S']
    T=c['T']
    R=c['R']
    Ball=c['Ball']
    exp=c['exponential']
    log=c['logarithm']
    ratio=c['ratio']
    p=Ball((lo*S)//1,0,2+((hi-lo)*S)//1)
    positive=[]
    negative=[]
    c['constants']()
    c['mesh']()
    c['match_mesh']()
    c['cut_test']()
    for t in c['tiles']:
        assert 12*(t.g.lo-t.small)>S
        if t.y or not (t.x>=S or t.x+t.d<=-S):
            continue
        if t.x>=S:
            a=t.x-S
            b=a+t.d
            z=t.g
            group=positive
        else:
            a=-S-t.x-t.d
            b=a+t.d
            z=Ball(0)-t.g
            group=negative
        assert z.x>t.small
        # |log(z+e)-log(z)| <= r/(|z|-r)
        l=log(z)
        w=Ball(l.x,l.y,l.r+ratio(t.small,z.lo-t.small))
        y=exp((Ball(0)-p)*w)
        group.append((a,b,-y.y,y.r))
    length=0
    minima=[S,S,S]
    for a,b,y,r in positive:
        for e,h,v,q in negative:
            left,right=max(a,e),min(b,h)
            if left>=right: continue
            assert T<=left<right<=R-S
            length+=right-left
            diff=y-r-abs(v)-q
            if left<S//8:
                minima[0]=min(minima[0],diff)
            if right>S//8:
                minima[1]=min(minima[1],diff)
            if left*50<S and right*100>S:
                minima[2]=min(minima[2],diff)
    assert length==R-S-T
    print("Scaled jump lower bounds, in millionths:",[x*10**6//S for x in minima])
    assert minima[0]>0 and 50*minima[1]>-S and 200*minima[2]>S
    n=80
    # pi times the coefficient. Positive band, outer cut and outer square.
    assert Q(1,40000)*Q(50,51)**(n+1) > Q(1,50*n)*Q(8,9)**n+20*Q(4,5)**n
    print("All remaining orders strictly positive.")

if __name__=='__main__':
    assert len(sys.argv)==3
    finite(runpy.run_path(sys.argv[1])['g'])
    jumps(runpy.run_path(sys.argv[2]))
