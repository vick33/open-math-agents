"""Count labelled unrooted displaying binary trees. Exhaustive finite bases for the length reduction."""
from run import instance
from time import monotonic
from collections import Counter
import sys
def count(words,low):
    state=[(words[0],0,0)]
    for i,w in enumerate(words[1:]):
        z=1<<i
        nxt=[]
        for a,b,mask in state:
            l,r=a|w,b|w
            c=l&b
            if not (c & ((c>>1)|((c>>2)&low))):nxt.append((l,b,mask))
            c=a&r
            if not (c & ((c>>1)|((c>>2)&low))):nxt.append((a,r,mask|z))
        state=nxt
    clusters={v for a,b,v in state if v}
    full=(1<<(len(words)-1))-1
    ways={}
    for v in sorted(clusters,key=int.bit_count):
        if not v&(v-1):ways[v]=1
        else:
            t=v&-v
            ans=sum(w*ways.get(v^s,0) for s,w in ways.items() if s&t and s&v==s)
            if ans:ways[v]=ans
    return ways.get(full,0)

def predictions(p):
    h=2*p
    # Lists of counts for column 2j, column 2j+1 and rows a_j,b_j,c_j.
    d={0:(1,5,5,3,3),h:(5,1,5,1,3),p:(5,5,25,1,3)}
    for j in (1,p+1):d[j]=(3,11,11,1,5)
    for j in (p-1,h-1):d[j]=(11,3,11,1,3)
    return [d.get(j,(11,11,43,1,5)) for j in range(h+1)]

def audit(p):
    start=monotonic()
    C,_=instance(p)
    low=sum(1<<(4*i) for i in range(len(C)))
    words=[sum(1<<(4*j+c-1) for j,c in enumerate(row) if c<=3) for row in zip(*C)]
    assert count(words,low)==0
    test=predictions(p)
    for j,wanted in enumerate(test):
        got=[]
        for i in (2*j,2*j+1):
            mask=~(7<<(4*i))
            got.append(count([v&mask for v in words],low))
        for t in (3*j,3*j+1,3*j+2):
            got.append(count(words[:t]+words[t+1:],low))
        assert tuple(got)==wanted,(p,j,got,wanted)
    print(p,len(words),len(C),len(test)*5+1,round(monotonic()-start,3),flush=True)

if __name__=='__main__':
    lo,hi=map(int,sys.argv[1:])
    for p in range(lo,hi+1):audit(p)

