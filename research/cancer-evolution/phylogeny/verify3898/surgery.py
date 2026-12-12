"""Audit the reindexing used for shorter and longer six-state tables."""
from run import instance
from functools import lru_cache

def canon(col):
    seen={}
    return bytes(seen.setdefault(x,len(seen)) for x in col)

def audit(p):
    C,_=instance(p)
    D,_=instance(p-1)
    h=2*p
    F=[canon(col) for col in D]
    seen=set()
    for e in range(h+1):
        for choose in (min,max):
            sites=[choose(i for i in range(base+9,base+p-8) if abs(i-e)>=9) for base in (0,p)]
            removed,cols,neighbors=set(),set(),[]
            for i in sites:
                forward=i<e
                first=3*i-1 if forward else 3*i+2
                gone={3*i,first,3*i+1 if forward else 3*i+4}
                removed.update(gone)
                k=i if forward else i-1
                cols.update([2*k+1,2*k+2])
                local=set()
                for j in (range(i-3,i+2) if forward else range(i-2,i+3)):
                    local.update([2*j+1,2*j+2])
                neighbors.append((local,{t+offset for t in gone for offset in (-3,0,3)}))
            rows=[x for x in range(len(C[0])) if x not in removed]
            keep=[x for x in range(len(C)) if x not in cols]
            ep=e-sum(i<e for i in sites)
            assert all(rows[3*ep+t]==3*e+t for t in range(3))
            assert all(keep[2*ep+t]==2*e+t for t in range(2))
            key=tuple(sites),tuple(i<e for i in sites)
            if key in seen:continue
            seen.add(key)
            for x,y in enumerate(keep):
                for L,N in neighbors:
                    if y not in L:
                        assert len({C[y][t] for t in N})==1,(e,sites,y,N)
                if all(y not in L for L,_ in neighbors):
                    assert canon(C[y][t] for t in rows)==F[x],(e,sites,x,y)
    print(p,len(seen),2*(h+1),'OK')
if __name__=='__main__':
    for p in [*range(36,45),50,100]:audit(p)
