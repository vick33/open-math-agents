"""Audit a coefficient file by equitable refinement on all labelled states."""
from collections import defaultdict
from pathlib import Path
from random import Random
import numpy as np
import json

c = json.loads((Path(__file__).parent/'coefficients.json').read_text())
D,Q,P = (c[k] for k in ('D','Q','P'))
assert len(D)==len(Q)==230 and len(P)==226
assert min(D)>0 and min(P)>0
def conv(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    return v
assert conv([0]*11+[12],D)==[x+y for x,y in zip(conv([1]*12,Q),conv([0]*11+[1,-2,1],P)+[0,0])]

# Alternate labelling: vertices 0..3 form a matching on Z4, 4..11
# form the graph on Z8 with edges of distance 1,3 or 4.
adj = [[(i+2)%4,4+i,8+i] for i in range(4)]
adj += [[i%4]+[4+(i+k)%8 for k in (1,3,4,5,7)] for i in range(8)]
assert all(i in adj[j] for i in range(12) for j in adj[i])
arrows=[]
for x in range(4096):
    events=[]
    for i,neighbors in enumerate(adj):
        for j in neighbors:
            if (x >> i ^ x >> j)&1:
                events.append((x ^ (1<<j), (x>>i)&1, 6//len(neighbors)))
    arrows.append(events)
colors=[x.bit_count() for x in range(4096)]
while True:
    classes={}
    new=[]
    for x,events in enumerate(arrows):
        acc=defaultdict(int)
        for y,bit,rate in events:
            acc[colors[y],bit]+=rate
        signature=(colors[x],tuple(sorted(acc.items())))
        new.append(classes.setdefault(signature,len(classes)))
    if colors==new:
        break
    colors=new
n=len(classes)-2
print('Transient classes from rate refinement',n)
assert colors[0]==0 and colors[-1]==n+1
rates=np.zeros((2,n,n+2),dtype=np.int64)
for s in range(1,n+1):
    for y,bit,rate in arrows[colors.index(s)]:
        rates[bit,s-1,s]+=rate
        rates[bit,s-1,colors[y]]-=rate

def solve(a,b,p):
    A=((a*rates[1]+b*rates[0])[:,1:])%p
    A[:,-1]=(-A[:,-1])%p
    for i in range(n):
        k=next(k for k in range(i,n) if A[k,i])
        A[[i,k]]=A[[k,i]]
        A[i,i:]=A[i,i:]*pow(int(A[i,i]),-1,p)%p
        A[i+1:,i:]=(A[i+1:,i:]-A[i+1:,i:i+1]*A[i,i:])%p
    z=[0]*(n+2)
    z[-1]=1
    for i in reversed(range(n)):
        z[i+1]=(int(A[i,-1])-sum(int(A[i,j])*z[j+1] for j in range(i+1,n)))%p
    f=[z[s] for s in colors]
    for x,events in enumerate(arrows):
        assert sum((a if bit else b)*rate*(f[x]-f[y]) for y,bit,rate in events)%p==0
    def ev(co):
        return sum(v*pow(a,i,p)*pow(b,len(co)-1-i,p) for i,v in enumerate(co))%p
    assert ev(D) and (sum(f[1<<i] for i in range(12))*ev(D)-ev(Q))%p==0

rng=Random(316)
points=[(1,100),(1,1),(100,1),(10001,10000),(9999,10000)]
points += [(rng.randint(1,1000),rng.randint(1,1000)) for _ in range(19)]
for prime in (1000000007,1000000009):
    for a,b in points:
        solve(a,b,prime)
    print('All labelled residuals and uniform means passed for',len(points),'points modulo',prime)
print('Exact coefficient identity and positivity passed')
