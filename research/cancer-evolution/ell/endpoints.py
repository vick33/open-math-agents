"""Dyadic residual certificates for the signs at the published peak brackets.
The block solve is a source of guesses only. Includes no code from the candidate.
"""
from pathlib import Path
from fractions import Fraction as F
import ast, hashlib, os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import numpy as np
Q=1<<24
S=1<<128

def system(n):
    N=2*n+2
    # All count states, with the two sides distinguished. Group by mutant count.
    layers=[[] for _ in range(N+1)]
    for i in range(n+1):
        for j in range(n+1):
            for a,b in [(0,0),(0,1),(1,0),(1,1)]:
                state=i,j,a,b
                layers[sum(state)].append(state)
    states=sum(layers,[])
    index={s:i for i,s in enumerate(states)}
    blocks=[]
    z=1
    for layer in layers[1:-1]:
        blocks.append(slice(z,z+len(layer)))
        z+=len(layer)
    sizes=(n,n,1,1)
    adjacent=((0,1,2),(0,1,3),(0,3),(1,2))
    rates=(n+1,n+1,2*n,2*n)
    rows=[]
    for state in states[1:-1]:
        lo=[];hi=[]
        for target,parents in enumerate(adjacent):
            for up in (0,1):
                dest=list(state)
                dest[target]+=2*up-1
                targets=sizes[target]-state[target] if up else state[target]
                w=targets*sum(rates[h]*(state[h] if up else sizes[h]-state[h]) for h in parents)
                if w:
                    (hi if up else lo).append((index[tuple(dest)],w))
        rows.append((lo,hi))
    return rows,blocks,[index[tuple(int(i==j) for i in range(4))] for j in range(4)]

def test(n,data,z):
    rows,blocks,unit=data
    p=Q+z
    N=2*n+2
    L=len(rows)+2
    low=[];high=[];diags=[0]
    for k,sl in enumerate(blocks):
        m=sl.stop-sl.start
        left=blocks[k-1] if k else slice(0,1)
        right=blocks[k+1] if k+1<len(blocks) else slice(L-1,L)
        A=np.zeros((m,left.stop-left.start))
        C=np.zeros((m,right.stop-right.start))
        for i in range(sl.start,sl.stop):
            lo,hi=rows[i-1]
            total=0
            for j,w in lo:
                A[i-sl.start,j-left.start]=w*Q
                total+=w*Q
            for j,w in hi:
                C[i-sl.start,j-right.start]=w*p
                total+=w*p
            diags.append(total)
        low.append(A);high.append(C)
    # Block elimination. Ignore the absorbing rows in the correction solve.
    inv=[];back=[]
    for k,sl in enumerate(blocks):
        D=np.diag(np.array(diags[sl],dtype=float))
        if k:D-=low[k]@back[k-1]
        inv.append(np.linalg.inv(D))
        back.append(inv[-1]@high[k])
    def refine(v,rhs):
        for step in range(5):
            residual=[0]
            for i,(lo,hi) in enumerate(rows,1):
                residual.append(rhs[i]-diags[i]*v[i]+
                    Q*sum(w*v[j] for j,w in lo)+p*sum(w*v[j] for j,w in hi))
            err=max(map(abs,residual))
            if err < S//(1<<58) or step==4:break
            x=np.zeros(L)
            for k,sl in enumerate(blocks):
                b=np.array(residual[sl],dtype=float)
                if k:b+=low[k]@x[blocks[k-1]]
                x[sl]=inv[k]@b
            for k in reversed(range(len(blocks)-1)):
                x[blocks[k]]+=back[k]@x[blocks[k+1]]
            v=[a+round(float(b)) for a,b in zip(v,x)]
        return v,F(err,S*min(diags[1:]))
    f,e=refine([0]*(L-1)+[S],[0]*L)
    rhs=[0]+[Q*sum(w*(f[j]-f[i]) for j,w in hi) for i,(_,hi) in enumerate(rows,1)]
    y,dy=refine([0]*L,rhs)
    jumps=4*N*N
    err=jumps*(dy+2*jumps*e)
    delta=F(sum(w*y[i] for i,w in zip(unit,(n,n,1,1))),N*S)
    r=F(p,Q)
    d=sum(r**j for j in range(N))
    slope=r**(N-2)*sum((N-1-j)*r**j for j in range(N))/d**2
    gap=slope-delta
    assert abs(gap)>err
    return (1 if gap>0 else -1),abs(gap),err

if __name__=='__main__':
    source=Path(__file__).with_name('run.py').read_bytes()
    assert hashlib.sha256(source).hexdigest()=='740e08fb7089f952bdad0805c5abe7582b23274da3699e275bd7893101bf0f3c'
    loc=next(ast.literal_eval(a.value) for a in ast.walk(ast.parse(source)) if isinstance(a,ast.Assign) and getattr(a.targets[0],'id',None)=='loc')
    assert len(loc)==31
    for n,z in enumerate(loc,2):
        data=system(n)
        l,u=(test(n,data,z+i) for i in (0,1))
        assert l[0]==1 and u[0]==-1
        print(2*n+2,z,min(abs(l[1])//l[2],abs(u[1])//u[2]),flush=True)
