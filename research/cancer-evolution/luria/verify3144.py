"""Independent check of Left to Solve biology desk note #3144 and extension to order 100.
Use Python 3 without -O. All inequalities use fractions, floats are for display.
"""
from fractions import Fraction as F
from math import factorial as fac
L,J=240,10
D=fac(L+2)
P=[0,360,60,60,14,23] # g=P(z)+u where h=720z
P=[x*720**i//720 for i,x in enumerate(P)]
r=F(19,20)
m=F(1,10)
# A stores coefficients of the rising product indexed by (u-degree, z-degree).
# T stores the series multiplied by D to clear every factorial denominator.
A={(0,0):1}
T=[[0]*(L+1) for _ in range(J+1)]
def multiply(A,n,b):
    C={}
    for (j,i),x in A.items():
        if j<J: C[j+1,i]=C.get((j+1,i),0)+x*b
        for t,y in enumerate([n]+P[1:]):
            if i+t<=L: C[j,i+t]=C.get((j,i+t),0)+x*y*b**(t>0)
    return C
for n in range(L+1):
    if n: A=multiply(A,n,1)
    C=A if n%2 else multiply(A,n,2)
    s=(-1)**n*720**n*(D//fac(n+2-n%2))
    for (j,i),v in C.items():
        if n+i<=L:T[j][i+n]+=s*v
assert T[1][0]==D
# Reciprocal of the linear-in-u coefficient through degree 12.
Q=[F(1)]
for k in range(1,13):
    Q.append(-sum(Q[k-i]*T[1][i] for i in range(1,k+1))/D)
norms=[0]*3
w=r/720
for j,row in enumerate(T):
    for i in range(L+13):
        v=sum(Q[k]*row[i-k] for k in range(max(0,i-L),min(i,12)+1))/D
        norms[min(2,j)]+=abs(v-(j==1 and i==0))*w**i*m**j
t=1-sum(x*w**i for i,x in enumerate(P))
tail=sum(abs(x)*w**i for i,x in enumerate(Q))*(r**(L+1)*(L+1+1/(1-r))+(m/t)**(J+1)/(1-r))
print([float(x) for x in norms+[tail]],flush=True)
assert all(x<F(y,1000) for x,y in zip(norms+[tail],[62,5,11,3]))
# Independently recover the Taylor coefficients in the original h coordinate.
N=100
a=[[F(fac(n))] for n in range(N+1)]
g=[F(0)]
for k in range(1,N+1):
    v=F(0)
    for n in range(1,k+1):
        i=k-n
        aa=a[n][i]
        v+=-aa/fac(n+1) if n%2 else (n*aa+2*sum(g[t]*a[n][i-t] for t in range(1,i+1)))/fac(n+2)
    g.append(-v)
    assert g[k]>0
    a[0].append(F(0))
    for n in range(1,N-k+1):
        a[n].append(n*a[n-1][k]+sum(g[t]*a[n-1][k-t] for t in range(1,k+1)))
print(g[60],g[100])
for n in [84,100]:
    x=F(1,2)
    E=m*(x/r)**(n+1)/(1-x/r)
    for b in [60,n-20]:
        S=sum(g[k]*x**k for k in range(b+1,n+1))
        print(n,b,float(E),float(S-E),float(S+E),float(g[b+1]*x**(b+1)))
        assert E<g[b+1]*x**(b+1) and S+E<F(1,10**21)
        if n==100: assert S+E < (F(4903,10**25) if b==60 else F(3328,10**31))
