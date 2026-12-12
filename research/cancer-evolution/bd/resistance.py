"""Exact resistance filter for the five candidates found by scan.cpp."""
from fractions import Fraction as F
from pathlib import Path
import re

def inverse(A):
    n=len(A)
    M=[list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        d=M[i][i]
        assert d>0
        M[i]=[x/d for x in M[i]]
        for k,row in enumerate(M):
            if k!=i and row[i]:
                M[k]=[x-row[i]*y for x,y in zip(row,M[i])]
    return [row[n:] for row in M]

def check(m,a,b,ma,mb):
    n=m*(a+b)
    adj=[set() for _ in range(n)]
    for start,size,mask in [(0,m*a,ma),(m*a,m*b,mb)]:
        for i in range(size):
            for j in range(1,size):
                if mask & (1<<(min(j,size-j)-1)):
                    adj[start+i].add(start+(i+j)%size)
    for i in range(m*a):
        for j in range(m*b):
            if (i-j)%m==0:
                adj[i].add(m*a+j)
                adj[m*a+j].add(i)
    u=[F(1,len(neighbors)) for neighbors in adj]
    t=[sum(u[j] for j in neighbors) for neighbors in adj]
    # The inverse of B+uu^T has diagonal G_ii + 1/W^2.
    inv=inverse([[u[i]*u[j]*(j not in adj[i])+(i==j)*u[i]*t[i]
                  for j in range(n)] for i in range(n)])
    g={inv[i][i]-1/sum(u)**2 for i in range(n)}
    assert len(g)==1
    C=sum(-t[i]**2+u[i]*sum(((t[i]-u[j])*t[j]+(t[j]-u[i])*t[i])/
        (2-u[i]-u[j]) for j in adj[i]) for i in range(n))/n
    print(n,(m,a,b,ma,mb),'G_ii',g.pop(),'high-fitness coefficient',C)
for line in (Path(__file__).parent/'hits').read_text().splitlines():
    n,m,a,b,ma,mb=map(int,re.findall('[0-9]+',line)[:6])
    assert n==m*(a+b)
    check(m,a,b,ma,mb)
