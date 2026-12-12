"""Audit the stated witnesses in both directions and compare forced exclusions with the construction."""
from run import instance
from substitutions import choices
from edgeaudit import slots

def verify(p):
    C,_=instance(p)
    h=2*p
    n=3*(h+1)
    K=2*h+2
    exact={(t,k):set(L) for t,k,L in choices(h)}
    assert set(exact)=={(t,k) for t in range(n) for k in slots(t,n)}
    def mono(k,T):
        assert len({C[k][t] for t in T})==1
    def certify(k,edges,skip):
        for (t,index),labels in exact.items():
            if k!=index:continue
            survivors=set()
            for s in range(1,7):
                if s==C[k][t] or (t,s) in skip:continue
                q=C[k].copy()
                q[t]=s
                if all(len({q[i] for i in L}&{q[i] for i in R})<=1 for L,R in edges):
                    survivors.add(s)
            assert survivors==labels,(p,k,t,survivors,labels)
    for rev in (0,1):
        a=list(range(0,n,3))
        b=list(range(1,n,3))
        c=list(range(2,n,3))
        if rev:a,b,c=a[::-1],[c[-1]]+b[:0:-1],c[-2::-1]+[b[0]]
        def idx(k):return k if not rev else K-1-k
        mid=set(range(3*p,3*p+3))
        for j in range(h):
            u=c[j-1] if j else b[0]
            F=({b[0],u,a[j]},{c[j],b[j+1]})
            G=({u,b[j],b[j+1],b[0],a[j]},{c[j],a[j+1],c[j+1],c[h]})
            H=({c[j],b[j+1]},{a[j+1],c[j+1],c[h]})
            beta,alpha=idx(2*j+1),idx(2*j+2)
            mono(alpha,{u,b[j],b[j+1]})
            assert C[alpha][b[j]]!=C[alpha][c[j]]
            mono(beta,{b[j+1],c[j+1]})
            if j==0:
                mono(idx(0),{c[0],b[1]})
                mono(alpha,mid|{c[h]})
                assert C[alpha][c[h]]!=C[alpha][c[0]]
                mono(idx(4),{b[2],a[0]})
                H[0].add(a[0])
                for e in G,H:e[1].update(mid)
                certify(idx(0),[G,H],set())
            skip=set()
            if j==p:
                cut=C[idx(1)]
                assert cut[b[p]]==cut[c[p-1]]!=cut[b[p+1]]==cut[c[p]]
                skip.add((b[p+1],C[beta][b[p]]))
            certify(beta,[F,G,H],skip)
    print(p,len(exact),sum(map(len,exact.values())),flush=True)
if __name__=='__main__':
    for p in [*range(4,27),35,50,100]:verify(p)

