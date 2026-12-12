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
    H=trees(255)
    assert len(H)==135135
    byside=[bytearray((len(H)+7)//8) for _ in range(256)]
    for i,T in enumerate(H):
        for S in T:byside[S][i>>3]|=1<<(i&7)
    edge=[int.from_bytes(b,'little') for b in byside]
    @lru_cache(None)
    def allow(C):
        # Each endpoint test is a union of possible complete splits.
        answer=[]
        for x in C:
            y=sum(C)^x
            z=M^x^y
            value=0
            extra=z
            while True:
                A=x|extra
                value|=edge[A if A<256 else M^A]
                if not extra:break
                extra=(extra-1)&z
            answer.append(value)
        if len(C)==2:
            assert answer[0]==answer[1]
            return answer[0]
        a,b,c=answer
        return (a&b)|(b&c)|(a&c)
    D=Counter()
    for E in examples:
        for index in (-1,2,4):
            options=[]
            for j,C in enumerate(E):
                options.append([B for p,B in lifts.get((C,2+(j==index)),[]) if j>=3 or p==t<<j])
            if not all(options):continue
            D['liftable',index]+=1
            for full in product(*options):
                D['lifts',index]+=1
                possible=-1
                for B in full:
                    possible&=allow(B)
                    if not possible:break
                if possible:
                    D['display',index]+=1
                    if D['display',index]==1:print('possible',index,full,flush=True)
    print(D,round(monotonic()-start,3),flush=True)
if __name__=='__main__':run()
