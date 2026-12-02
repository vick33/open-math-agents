"""Finite Hankel-rank witnesses in characteristic two for the open and cyclic lemmas."""
from itertools import combinations,permutations
from pathlib import Path
from math import comb
from random import Random
import runpy
root=Path(__file__).parent
mul=runpy.run_path(str(root/"gaston-gf256-product.py"))["gf_mul"]
rank=runpy.run_path(str(root/"beauty-gf256-rank.py"))["gf_rank"]
def reference(a,b):
    v=0
    for i in range(8):
        if b&(1<<i):v^=a<<i
    while v.bit_length()>8:v^=0x11b<<(v.bit_length()-9)
    return v
M=[[mul(a,b) for b in range(256)] for a in range(256)]
assert all(M[a][b]==reference(a,b) for a in range(256) for b in range(256))
def prod(a,b):return M[a][b]
def power(x,n):
    v=1
    while n:
        if n&1:v=prod(v,x)
        x=prod(x,x);n>>=1
    return v
def coeffs(zs):
    t=[1]
    for z in zs:
        u=[0]*(len(t)+1)
        for i,c in enumerate(t):u[i]^=prod(z,c);u[i+1]^=c
        t=u
    return t
def choose_roots(w,zero,rng):
    for trial in range(200000):
        z=rng.sample(range(1,256),w if zero is None else w-1)
        if zero is not None:
            v=coeffs(z)
            if not v[zero] or not v[zero-1]:continue
            z.append(prod(v[zero-1],power(v[zero],254)))
        modes=[1]
        for x in z:modes+=[prod(v,x) for v in modes]
        if len(set(modes))==2**w:
            t=coeffs(z)
            if zero is not None:assert t[zero]==0
            return z,t
    raise RuntimeError("no field witness in search")
def transitions(w,h,t):
    states=sorted(sum(1<<i for i in sel) for sel in combinations(range(w),h))
    idx={s:i for i,s in enumerate(states)}
    rows=[]
    for s in states:
        row=[]
        for j,c in enumerate(t):
            if c and not s&(1<<j) and (s|(1<<j))&1:row.append((idx[(s|(1<<j))>>1],c))
        rows.append(row)
    return rows,idx
def advance(rows,v):
    out=[]
    for row in rows:
        a=0
        for j,c in row:a^=M[c][v[j]]
        out.append(a)
    return out
def moments(w,h,t,end,need_trace):
    rows,idx=transitions(w,h,t);n=len(rows);origin=idx[(1<<h)-1]
    principal=[];trace=[0]*(end+1)
    for start in range(n) if need_trace else [origin]:
        v=[int(i==start) for i in range(n)]
        for k in range(end+1):
            trace[k]^=v[start]
            if start==origin:principal.append(v[start])
            v=advance(rows,v)
    return principal,trace
def multall(values):
    v=1
    for x in values:v=prod(v,x)
    return v
def direct(n,p,q,t,cyclic):
    s=0
    for pi in permutations(range(n)):
        vals=[]
        for i,j in enumerate(pi):
            d=j-i+p
            if cyclic:d%=n
            vals.append(t[d] if 0<=d<len(t) else 0)
        s^=multall(vals)
    return s
rng=Random(260913674)
assert rank([],prod)==0 and rank([[],[]],prod)==0
for h in range(30):
    m=[[rng.randrange(256) for _ in range(8)] for _ in range(5)]
    saved=[r.copy() for r in m]
    assert rank(m+[m[0]],prod)==rank(m,prod) and m==saved
cases=0;open_ranks=0
for w in range(2,7):
    for zero in [None]+(list(range(1,w)) if w>=3 else []):
        z,t=choose_roots(w,zero,rng);bound=2**w;end=w+2*bound
        cyclic=[0]*(end+1)
        for h in range(w+1):
            vals,tr=moments(w,h,t,end,True)
            cyclic=[a^b for a,b in zip(cyclic,tr)]
            if 0<h<w:
                d=comb(w,h)
                assert rank([vals[i:i+d] for i in range(d)],prod)==d
                assert all(vals[n]==direct(n,h,w-h,t,False) for n in range(5))
                open_ranks+=1
        for n in range(w+1,end+1):assert cyclic[n]==multall(1^power(v,n) for v in z)
        if w<=4:assert cyclic[w+1]==direct(w+1,1,w-1,t,True)
        N=w+1
        assert rank([cyclic[N+i:N+i+bound] for i in range(bound)],prod)==bound
        print("W",w,"missing",zero,"field roots",z,"all",bound,"cyclic modes",flush=True)
        cases+=1
print(cases,"cyclic full-rank witnesses and",open_ranks,"open full-rank witnesses verified")
