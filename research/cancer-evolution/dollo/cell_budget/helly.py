"""Find minimal incompatible sets of hereditary restrictions on fixed columns.
The oracle below enumerates trees. It does not use a closure-based recognizer."""
from itertools import product, combinations
from collections import Counter
from random import Random
from test_recognize import trees

def oracle(n):
    F=(1<<n)-1
    res=[{} for s in range(F+1)]
    for i,tree in enumerate(trees(F)):
        for g in tree:
            for loss in tree+(0,):
                if loss and loss&g!=loss:continue
                s=g^loss
                if s:res[s][loss]=res[s].get(loss,0)|(1<<i)
    return res

def valid(m,s,caps):
    bits=0
    for b,T in m[s].items():
        if any(b&~c==0 for c in caps):bits|=T
    return bits

def obstructions(baseline,requests):
    assert baseline
    # Stack all feasible subsets in increasing index order, pruning tautologies.
    entries=[x&baseline for x in requests if x&baseline!=baseline]
    out=Counter()
    def descend(first,available,selected):
        for j in range(first,len(entries)):
            v=entries[j]&available
            if v==available:continue
            if v:
                descend(j+1,v,selected+[j])
            else:
                for x in selected:
                    t=entries[j]
                    for y in selected:
                        if x!=y:t&=entries[y]
                    if not t:break
                else:
                    out[len(selected)+1]+=1
    descend(0,baseline,[])
    assert not out or max(out)<=3
    return out

def exhaustive():
    m=oracle(4)
    cols=[s for s in range(16) if 2<=s.bit_count()<=3]
    U=(1<<len(trees(15)))-1
    base={s:valid(m,s,[15]) for s in cols}
    events={s:[valid(m,s,[15^(1<<i)]) for i in range(4) if not s>>i&1] for s in cols}
    counts=Counter()
    cell=Counter()
    feasible=0
    # Every family on the ten nontrivial supports, including co-singletons.
    for mask in range(1<<len(cols)):
        b=U
        req=[]
        zero=[]
        for i,s in enumerate(cols):
            if mask>>i&1:
                b &=base[s]
                zero.extend(events[s])
                req.extend(events[s])
                req.append(m[s][0])
                if s.bit_count()==2:
                    req.append(valid(m,s,[1,2,4,8]))
        if not b: continue
        feasible+=1
        counts.update(obstructions(b,sorted(set(req))))
        cell.update(obstructions(b,sorted(set(zero))))
    print('4 rows, 1024 families, feasible',feasible,'minimal obstructions by size (duplicate request sets folded):',counts,'individual forbidden cells:',cell)
    caps=[1,2,4,8]
    a=[valid(m,s,caps) for s in [3,5,9]]
    assert not a[0]&a[1]&a[2]
    for i in range(3):assert a[i]&a[(i+1)%3]&base[[3,5,9][(i+2)%3]]
    print('Three-star requires all three size restrictions for infeasibility')

def randomtests(n,N):
    r=Random(3650+n)
    m=oracle(n)
    full=(1<<n)-1
    counts=Counter()
    cells=Counter()
    for _ in range(N):
        t=r.choice(trees(full))
        pool=sorted(set(x^y for x in t for y in t+(0,) if y&x==y and 1<(x^y).bit_count()<n))
        cols=r.sample(pool,r.randint(2,min(len(pool),10)))
        T=(1<<len(trees(full)))-1
        req=[]
        unit=[]
        for s in cols:
            T &=valid(m,s,[full])
            req.append(valid(m,s,[1<<i for i in range(n)]))
            req.append(valid(m,s,[r.getrandbits(n) for j in range(2)]))
            for i in range(n):
                if not s>>i&1:unit.append(valid(m,s,[full^(1<<i)]))
        # Deduplicate by restriction to feasible displays.
        def compact(data):
            d=sorted(set(z&T for z in data))
            return r.sample(d,min(len(d),14))
        counts.update(obstructions(T,compact(req+unit)))
        cells.update(obstructions(T,compact(unit)))
    print(n,'rows, sampled',N,'families, all requests:',counts,'individual cells:',cells,flush=True)

if __name__=='__main__':
    exhaustive()
    for n in (5,6,7,8):randomtests(n,1500)
