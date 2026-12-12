"""Non-path sharp examples. Exercise all unordered positive spoke lengths."""
def example(lengths,k):
    core=set(range(k-1))
    spokes=[]
    total=len(core)
    for n in lengths:
        spokes.append(list(range(total,total+n)))
        total+=n
    U=set(range(total))
    L=[]
    R=[]
    for i,spoke in enumerate(spokes):
        L.append(core|{spoke[0]})
        R.append({spokes[(i+1)%len(spokes)][-1]})
        for j,(a,b) in enumerate(zip(spoke,spoke[1:])):
            L.append({a,b})
            R.append(U-set(spoke[j:]))
    m=len(L)
    assert all(not l&r and len(U-l-r)<=m-2 for l,r in zip(L,R))
    assert max(map(len,L))==k
    for mask in range(1,1<<m):
        active=[i for i in range(m) if mask>>i&1]
        U0=set.union(*(L[i] for i in active))
        if all(R[i]&U0 for i in active):
            reached={active[0]}
            while True:
                add={i for i in active if any(L[i]&L[j] for j in reached)}-reached
                if not add:break
                reached.update(add)
            if len(reached)==len(active):
                assert len(active)==m
                continue
        assert len(active)<m
def lengths(m,lo=1):
    if m==0:yield ()
    for n in range(lo,m+1):
        for rest in lengths(m-n,n):yield (n,)+rest
if __name__=='__main__':
    for m in range(3,12):
        count=0
        for ns in lengths(m):
            if len(ns)<3:continue
            for k in (3,4,8):
                example(ns,k)
                count+=1
        print(m,count,'minimal conflicts confirmed')
