"""Exact substitution test. Uses the instance and the deletion lists in note 3898."""
from run import instance
from edgeaudit import paths,hull,good,fromparent
from collections import Counter
import json

def choices(h):
    for i in [0,1]:yield i,0,[2]
    for i in [3*h,3*h+2]:yield i,2*h+1,[3]
    for j in range(h):
        k=2*j+1
        yield 3*j,k,([2,4] if j==0 else [2,3,4,5])
        yield 3*j+2,k,([2] if j==0 else [3])
        yield 3*j+4,k,([1] if j in [0,h//2] else [1,5])
        if j==h-1:yield 3*h+2,k,[1,6]
        k+=1
        yield 3*j+3,k,([3,6] if j==h-1 else [2,3,5,6])
        yield 3*j+2,k,([3] if j==h-1 else [2])
        yield 3*j+4,k,([1] if j in [h-1,h//2-1] else [1,6])
        if j==0:yield 1,k,[1,4]

def cherry(par,n,x,y):
    # Consecutive b-leaves on the list become siblings.
    u,v=par[x],par[y]
    assert par[u]==v
    a=[t for t,z in enumerate(par) if z==u and t!=x][0]
    new=par.copy()
    new[y]=u
    new[a]=v
    return new

def test(p):
    C,T=instance(p)
    n=3*(2*p+1)
    results={}
    extra=0
    for i,k,S in choices(2*p):
        for s in S:
            par=T[k]
            if i%3==1 and (k%2==1 and s==5 or k%2==0 and s==6):
                a=i-3 if k%2==1 else i
                par=cherry(par,n,a,a+3)
                extra+=1
            X=fromparent(par,n)
            for l in (range(len(C)) if par is not T[k] else [k]):
                col=C[l].copy()
                if k==l:
                    assert col[i]!=s
                    col[i]=s
                assert len(set(col))==6
                assert good([hull(X[d] for d,v in enumerate(col) if v==z) for z in range(1,7)]),(p,i,k,s,l)
            results[i,k,s]=1
    assert len(results)==28*p and extra==4*p-4
    if p==25:
        assert set(results)=={(i,k,s) for i,k,a,ed in json.load(open('alledits.json')) for s,v in ed}
    print(p,len(results),extra,flush=True)
if __name__=='__main__':
    for p in [*range(4,27),35]:test(p)

