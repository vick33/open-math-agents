"""Look for a six-column obstruction having a nearly complete balanced split."""
from projectall import trees,columns,prod,monotonic,Counter,bits
from functools import lru_cache
from tree_mixed import count
from itertools import permutations,product
import sys
def search(n,k):
    then=monotonic()
    t=1<<(n-1)
    H=trees(t-1)
    M=2*t-1
    assert len(H)==prod(range(1,2*n-4,2))
    byside=[bytearray((len(H)+7)//8) for _ in range(t)]
    for i,T in enumerate(H):
        for S in T:byside[S][i>>3]|=1<<(i&7)
    edge=[int.from_bytes(b,'little') for b in byside]
    def allow(C):
        answer=[]
        for x in C:
            y=sum(C)^x
            z=M^x^y
            value=0
            extra=z
            while True:
                A=x|extra
                value|=edge[A if A<t else M^A]
                if not extra:break
                extra=(extra-1)&z
            answer.append(value)
        if len(C)==2:return answer[0]
        a,b,c=answer
        return (a&b)|(b&c)|(a&c)
    D=((1<<k)-1,t-(1<<k))
    B=allow(D)
    def maps():
        for aa,bb in product(permutations(range(k)),permutations(range(k,n-1))):
            yield aa+bb+(n-1,)
            if n-1==2*k:yield bb+aa+(n-1,)
    group=list(maps())
    taken=set()
    orbits=[]
    pair=[]
    for C in columns(M):
        if len(C)>5:continue
        X=tuple(sorted(x for x in C if x.bit_count()>1))
        if len(X) not in (2,3):continue
        Y=allow(X)
        if (B&Y).bit_count()<4 or B&~Y==0 or Y&~B==0:continue
        if X not in taken:
            orbits.append((X,Y))
            for p in group:taken.add(tuple(sorted(sum(1<<p[j] for j in bits(x)) for x in X)))
        if len(X)==2:pair.append((X,Y))
    print(n,k,len(H),B.bit_count(),len(orbits),len(pair),flush=True)
    bytree=[0]*len(H)
    for i,(_,Y) in enumerate(pair):
        for j in bits(Y&B):bytree[j]|=1<<i
    @lru_cache(maxsize=100000)
    def touch(X):
        z=0
        for j in bits(X):z|=bytree[j]
        return z
    masks=[(X,Y&B,Y&~B) for X,Y in pair]
    weights=Counter()
    def rec(A,out,E,selected,allowed):
        depth=len(selected)
        weights[depth]+=1
        if not out:return False
        for x in E:
            allowed&=touch(x)
            if not allowed:return False
        if depth==5:allowed&=~touch(A)
        else:allowed&=touch(A)
        while allowed:
            z=allowed&-allowed
            i=z.bit_length()-1
            X,yes,no=masks[i]
            allowed-=z
            if not no&out:continue
            if depth==5:
                rows=[''.join(next((str(k) for k,v in enumerate(C) if v&(1<<i)),'.') for C in selected+[X]) for i in range(n)]
                a=count(rows)
                b=[count(rows[:i]+rows[i+1:])[0] for i in range(n)]
                assert a[0]==0 and min(a[1:])>0
                weights["found"]+=1
                if weights['found']==1:print('column',rows,a,b,flush=True)
                if min(b):
                    print('row',rows,a,b,flush=True)
                    return True
                continue
            new=A&yes
            if new==A or new.bit_count()<5-depth:continue
            if rec(new,out&no,[v&yes for v in E]+[A&~yes],selected+[X],allowed):return True
        return False
    for X,Y in sorted(orbits,key=lambda v:(-len(v[0]),(B&v[1]).bit_count())):
        if rec(B&Y,Y&~B,[B&~Y],[D,X],(1<<len(pair))-1):break
    print(n,k,weights,round(monotonic()-then,3),flush=True)
if __name__=='__main__':
    for s in sys.argv[1:]:search(*map(int,s.split(',')))
