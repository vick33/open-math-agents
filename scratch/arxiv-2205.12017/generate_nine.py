import random
from itertools import combinations
from functools import lru_cache
import sys,time

def make():
    m=9;q=3
    rng=random.Random(8261)
    blocks=[sum(1<<j for j in c) for c in combinations(range(m),q)]
    pos={x:i for i,x in enumerate(blocks)}
    off=len(blocks);near=[]
    for i in range(2*off):
        b=blocks[i%off];base=i//off*off
        near.append(sum(1<<(base+j) for j,c in enumerate(blocks) if (b&c).bit_count()>=2))
    seq=[]
    for t in range(22000):
        a=rng.sample(range(m),m)
        z=sum(1<<pos[sum(1<<j for j in a[i:i+3])] for i in range(7))
        y=sum(1<<(off+pos[511^sum(1<<j for j in a[i:i+6])]) for i in range(4))
        seq.append((z|y,a))
    nodes=[];calls=0
    @lru_cache(None)
    def go(sel,ban):
        nonlocal calls
        calls+=1
        if calls%10000==0:print(calls,len(nodes),flush=True)
        if calls>=400000:raise RuntimeError('budget')
        best=15
        for row,a in seq:
            if row&sel:continue
            bits=row&~ban
            cost=bits.bit_count()
            if cost<best:
                best,choice,child=cost,a,bits
                if best==0:break
        assert best!=15
        ids=[]
        while child:
            bit=child&-child;child^=bit
            ids.append(go(sel|bit,ban|near[bit.bit_length()-1]))
        nodes.append([choice,ids])
        return len(nodes)-1
    root=go(0,0)
    import json,gzip
    from pathlib import Path
    Path(__file__).with_suffix('.json.gz').write_bytes(gzip.compress(json.dumps({'root':root,'nodes':nodes},separators=(',',':')).encode(),mtime=0))
    print('done',len(nodes))

if __name__=='__main__':make()
