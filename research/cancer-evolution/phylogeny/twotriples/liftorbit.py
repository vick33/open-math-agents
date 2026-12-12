"""Lift projected survivors with three private owners. Test whether D can be essential."""
from projectall import search,trees,columns,intersects,Counter,lru_cache,monotonic,prod,product
def run():
    examples=search(7)
    t=64
    U=63
    V=448
    M=511
    start=monotonic()
    lifts={}
    for B in columns(M):
        if len(B)>5:continue
        blocks=tuple(x for x in B if x.bit_count()>1)
        if len(blocks) not in (2,3):continue
        cross=[x for x in blocks if x&U and x&V]
        if len(cross)>1:continue
        proj=tuple((x&U)|(t if x&V else 0) for x in blocks if x&U)
        if len(proj)<2:continue
        private=(cross[0]&V) if cross else 0
        if private.bit_count()!=1:private=0
        lifts.setdefault((proj,len(blocks)),[]).append((private,blocks))
    H=trees(63)
    assert len(H)==945
    byside=[bytearray((len(H)+7)//8) for _ in range(64)]
    for i,T in enumerate(H):
        for S in T:byside[S][i>>3]|=1<<(i&7)
    edge=[int.from_bytes(b,'little') for b in byside]
    @lru_cache(None)
    def allow(C):
        bad=0
        for S in range(1,64):
            if sum(bool(S&B and B&~S) for B in C)>=2:bad|=edge[S]
        return ((1<<945)-1)^bad
    D=Counter()
    unique=set()
    from itertools import permutations
    from tree_mixed import count
    def canon(full):
        best=None
        for perm in permutations(range(6)):
            for suf in permutations(range(6,9)):
                p=perm+suf
                key=tuple(sorted(tuple(sorted(sum(1<<p[j] for j in range(9) if x>>j&1) for x in B)) for B in full))
                if best is None or key<best:best=key
        return best
    for E in examples:
        for index in (-1,2,4):
            options=[]
            for j,C in enumerate(E):
                options.append([B for p,B in lifts.get((C,2+(j==index)),[]) if j>=3 or p==t<<j])
            if not all(options):continue
            D['liftable',index]+=1
            for full in product(*options):
                D['lifts',index]+=1
                z=0
                for v in (64,128,256):
                    small=[tuple((x&U)|(t if x&V&~v else 0) for x in blocks if x&U) for blocks in full]
                    z+=bool(intersects([allow(C) for C in small]))
                D['survival',index,z]+=1
                if z==3:
                    key=canon(full)
                    if key not in unique:
                        unique.add(key)
                        rows=[''.join(next((str(k) for k,v in enumerate(B) if v&(1<<i)),'.') for B in key) for i in range(9)]
                        print('orbit',key,rows,count(rows),flush=True)
    print(D,round(monotonic()-start,3),flush=True)
if __name__=='__main__':run()
