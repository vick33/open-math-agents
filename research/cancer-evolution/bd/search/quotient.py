"""Enumerate equitable partitions on 11 vertices up to prescribed cell count."""
from math import gcd,lcm
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import sys
import json

def partitions(k):
    for sizes in combinations_with_replacement(range(1,13-k),k):
        if sum(sizes)==11:
            yield sizes

def matrices(s):
    k=len(s)
    ij=list(combinations(range(k),2))
    opts=[[(r*s[j]//g,r*s[i]//g) for r in range(g+1)]
          for i,j in ij for g in [gcd(s[i],s[j])]]
    q=[[0]*k for _ in s]
    diags=list(product(*(range(0,m,2 if m%2 else 1) for m in s)))
    for pairs in product(*opts):
        for (i,j),(u,v) in zip(ij,pairs):
            q[i][j],q[j][i]=u,v
        seen={0}
        for _ in s:
            seen.update(j for i in list(seen) for j,d in enumerate(q[i]) if d)
        if len(seen)!=k:
            continue
        sums=[sum(row)-row[i] for i,row in enumerate(q)]
        for diag in diags:
            d=tuple(map(sum,zip(sums,diag)))
            if any(s[i]==s[i-1] and (d[i],diag[i])<(d[i-1],diag[i-1]) for i in range(1,k)):
                continue
            if min(d)==max(d):
                continue
            for i,v in enumerate(diag):q[i][i]=v
            yield q,d

M=lcm(*range(1,11))
D=lcm(*(2*a*b-a-b for a in range(1,11) for b in range(1,11) if a*b>1))
def score(s,q,d):
    u=[M//v for v in d]
    t=[sum(x*y for x,y in zip(row,u)) for row in q]
    result=-2*D*sum(a*x*x for a,x in zip(s,t))
    for i,di in enumerate(d):
        for j in range(i+1):
            if q[i][j]:
                dj=d[j]
                assert di*dj>1
                e=(t[i]-u[j])*t[j]+(t[j]-u[i])*t[i]
                result+=s[i]*q[i][j]*(1+(i!=j))*(di+dj)*e*(D//(2*di*dj-di-dj))
    return result

def refine(q):
    c=[0]*len(q)
    while True:
        m={}
        out=[]
        for i,row in enumerate(q):
            a=[0]*(max(c)+1)
            for x,y in zip(row,c):a[y]+=x
            out.append(m.setdefault((c[i],*a),len(m)))
        if c==out:return len(m)
        c=out

if __name__=='__main__':
    for k in range(3,int(sys.argv[1])+1):
        tot=Counter()
        for s in partitions(k):
            n=0
            for q,d in matrices(s):
                tot['visited']+=1
                r=score(s,q,d)
                if r>=0 and refine(q)==k:
                    print(json.dumps([s,q,r]))
                    n+=1
                    tot['retained']+=1
            if n:print(s,n,file=sys.stderr)
        print(k,tot,file=sys.stderr)
