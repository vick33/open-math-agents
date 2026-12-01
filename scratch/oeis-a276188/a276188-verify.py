"""Verify the finite census with elementary arithmetic and exact ECPP order bounds."""
from functools import lru_cache
import json, sys
from pathlib import Path
from math import gcd, isqrt, prod

def verify(data,certificates):
    @lru_cache(None)
    def prime(n):
        if n<=1000:
            return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
        cert=certificates[str(n)]
        if cert[0]=='L':
            _,a,factors=cert
            r=n-1
            for q in factors:
                assert q<n and prime(q) and r%q==0
                while r%q==0:r//=q
                assert gcd(pow(a,(n-1)//q,n)-1,n)==1
            return r==1 and pow(a,n-1,n)==1
        assert cert[0]=='E'
        chain=cert[1]
        assert chain[0][0]==n
        end=chain[-1]
        q=(end[0]+1-end[1])//end[2]
        assert 1<q<n and q<2**64 and prime(q)
        for N,t,s,a,point in reversed(chain):
            assert N%2 and N%3 and t*t<4*N and s>0 and s*q==N+1-t
            # q > (N^(1/4) + 1)^2 by exactly squared integer comparisons.
            assert q>1 and (q-1)**2>N and ((q-1)**2+N)**2>4*(q+1)**2*N
            x,y=point
            b=(y*y-x**3-a*x)%N
            assert gcd(4*a**3+27*b*b,N)==1
            def add(L,R):
                if L is None:return R
                if R is None:return L
                x,y=L;u,v=R
                if x==u and (y+v)%N==0:return None
                if x==u:
                    assert y==v
                    h=(3*x*x+a)*pow(2*y,-1,N)%N
                else:h=(v-y)*pow(u-x,-1,N)%N
                z=(h*h-x-u)%N
                return z,(h*(x-z)-y)%N
            def mul(k,A):
                B=None
                while k:
                    if k&1:B=add(A,B)
                    A=add(A,A);k//=2
                return B
            U=mul(s,(x%N,y%N))
            assert U is not None and mul(q,U) is None
            q=N
        return q==n
    rows=data['rows']
    assert [r['n'] for r in rows]==sorted({r['n'] for r in rows})
    assert sorted(set(range(1,data['upper']+1))-{r['n'] for r in rows})==data['unresolved']
    h0,h1=1,1;p0,p1=0,1;by_index={r['n']:r for r in rows};hits=[]
    for n in range(1,data['upper']+1):
        H,P=h1,p1
        h0,h1=h1,2*h1+h0;p0,p1=p1,2*p1+p0
        if n not in by_index:continue
        row=by_index[n];w=0;po=P
        while po%2==0:w+=1;po//=2
        assert (H,P,w)==(row['H'],row['P'],row['v2'])
        assert H*H-2*P*P==(-1)**n
        k=H*H+2*P*P
        assert k==row['k']
        counts=[]
        for a,fs in zip((H,po),row['factors'],strict=True):
            assert len({q for q,e in fs})==len(fs) and all(e>0 and q>2 and prime(q) for q,e in fs)
            assert prod(q**e for q,e in fs)==a
            counts.append(prod(2*e+1 for q,e in fs))
        assert counts==row['counts']
        if counts[0]==counts[1]:hits.append(n)
    return {'verified_rows':len(rows),'unresolved':data['unresolved'],'hits':hits,'verified_prime_inputs':prime.cache_info().currsize}

if __name__=='__main__':
    d,c=(json.loads(Path(f).read_text()) for f in sys.argv[1:])
    print(json.dumps(verify(d,c)))
