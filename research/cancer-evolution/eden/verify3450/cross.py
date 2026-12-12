from collections import Counter
import sys
import numpy as np
def verify(n):
    ns={'__name__':'test'}
    exec(open(sys.argv[1]).read().replace('N = 12','N = %d'%n),ns)
    def rows(s):
        return tuple(min(r, default=9) for r in s)
    def reconstruct(s,p):
        f=rows(s)
        a=[set(r) for r in s]
        for j,r in enumerate(a):
            if r:
                r.update(range(f[j],min(f[j-1],f[(j+1)%n],[4,3,3,2][p])+1))
        return a
    def key(s):
        row=tuple(tuple(sorted(x)) for x in s)
        return min(r[j:]+r[:j] for j in range(n) for r in [row,row[::-1]])
    def transition(a, j, h):
        if h in a[j]:return
        b=list(a)
        b[j]=b[j]|{h}
        if h==-1: b=[{k+1 for k in r} for r in b]
        f=rows(b)
        m=f.count(0)
        p= (1 in f) if m==1 else min(3,m)
        c=[{x} if x <= [4,3,3,2][p] else set() for x in f]
        for i,k in enumerate(f):
            lo,hi=sorted((f[i-1],f[(i+1)%n]))
            if k==0:
                if p==0:
                    c[i].update([1,2])
                    if lo==2 and hi>3 and 3 in b[i]: c[i].add(3)
                elif p==1:
                    c[i].add(1)
                    if lo==1 and hi>2 and 2 in b[i]: c[i].add(2)
                elif 1 in b[i]:c[i].add(1)
                elif p==2 and 2 in b[i]:c[i].add(2)
            elif k==1 and p==1 and hi>2 and 2 in b[i]: c[i].add(2)
        assert all(r<=t for r,t in zip(reconstruct(c,p),b))
        return c
    tables={}; groups={}; indices={}; states=[]
    total=0
    for p in (3,2,1,0):
        tables[p],groups[p],total=ns['enumerate_phase'](p,total)
        for start,addr in groups[p]:
            for digits in ns['words'](p,addr).T:
                s=[{j for j in range(5) if ns['masks'][p][d]>>j&1} for d in digits]
                k=key(s)
                assert k not in indices
                indices[k]=len(states)
                states.append(s)
    first=groups[0][0][0]
    arrows=0
    data=[]
    oracle=[]
    special=[0,0]
    for s in states:
        special[0]+=any(r=={0,2} for r in s)
        special[1]+=any(r=={0,1,2,3} for r in s)
    for p in (3,2,1,0):
        for start,addr in groups[p]:
            _,counts,off,packed=ns['block'](p,start,addr,tables,total-first)
            data.append((start,counts,off,packed))
            for i,rate in enumerate(counts):
                state=states[start+i]
                a=reconstruct(state,p)
                expected=Counter()
                terms=[]
                for r,sites in enumerate(a):
                    for h in sites:
                        for u,v in [(r,h-1),(r,h+1),((r+1)%n,h),((r-1)%n,h)]:
                            t=transition(a,u,v)
                            if t is None or t==state and v>=0:continue
                            idx=indices[key(t)]
                            terms.append((idx,v<0))
                            expected[idx+(total-first if v<0 and p==0 else 0)]+=1
                got=Counter()
                for x in packed[off[i]:off[i+1] if i+1<len(off) else len(packed)]:
                    got[int(x)//4]+=int(x)%4+1
                assert expected==got and sum(got.values())==rate,(p,state,expected,got)
                arrows+=int(rate)
                oracle.append(terms)
    S=10**12
    old=[((7919*i+1)*499979 % (5*S))-S for i in range(total)]
    arr=np.zeros(total+total-first,dtype=np.int64)
    arr[:total]=old
    for it in range(4):
        new=[]
        for terms in oracle:
            z=S+sum(old[i] if adv else new[i] for i,adv in terms)
            new.append(-((-z)//len(terms)))
        B=max(y-x for y,x in zip(new,old))
        arr[total:]=arr[first:total]
        upper=-100*S
        for start,d,offset,out in data:
            prev=arr[start:start+len(d)]
            y=(S+np.add.reduceat(arr[out>>2]*((out&3)+1),offset)+(d-1))//d
            upper=max(upper,int((y-prev).max()))
            prev[:]=y
        assert B==upper and new==arr[:total].tolist()
        old=[x-new[0] for x in new]
        arr[:total]-=arr[0]
    assert min(special)>0
    print(n,total,arrows,*special,B,flush=True)
for n in [5,6,7,8]:verify(n)
