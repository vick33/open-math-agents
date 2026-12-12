"""Use bitsets of labelled binary trees as a separate oracle for permitted losses."""
from constrained import solve
from test_recognize import trees
from itertools import product, permutations
from random import Random
from collections import Counter

def catalogue(n):
    full=(1<<n)-1
    m=[{} for s in range(full+1)]
    for i,t in enumerate(trees(full)):
        for g in t:
            for b in t+(0,):
                if b&g==b and b!=g:
                    d=m[g^b]
                    d[b]=d.get(b,0)|(1<<i)
    return m

def exhaustive():
    # 6 possibilities on each pair: absent, only empty loss, either choice
    # of one permitted singleton, either singleton but not both, unrestricted.
    # 3 on each 3-set. One representative per permutation orbit.
    n=4
    pool=[s for s in range(16) if 2<=s.bit_count()<=3]
    menus=[]
    for s in pool:
        a=[1<<i for i in range(4) if not s>>i&1]
        menus.append([(),(0,),*((x,) for x in a)] + ([tuple(a),(sum(a),)] if len(a)==2 else []))
    units=[1]
    for m in menus: units.append(units[-1]*len(m))
    maps=[]
    for perm in permutations(range(4)):
        def tr(s):return sum(1<<p for i,p in enumerate(perm) if s>>i&1)
        lookup=[]
        for j,s in enumerate(pool):
            dest=pool.index(tr(s))
            lookup.append([units[dest]*menus[dest].index(tuple(sorted(map(tr,entry)))) for entry in menus[j]])
        maps.append(lookup)
    used=bytearray(units[-1])
    for i in range(len(used)):
        if used[i]: continue
        x=[i//v%len(m) for v,m in zip(units,menus)]
        orbit=set(sum(a[b] for a,b in zip(tab,x)) for tab in maps)
        for k in orbit:used[k]=1
        yield [(s,m[j]) for s,m,j in zip(pool,menus,x) if j],len(orbit)

def randomcases(n):
    r=Random(5500+n)
    X=(1<<n)-1
    for i in range(2500):
        t=r.choice(trees(X))
        options=[(g^b,b) for g in t for b in t+(0,) if b&g==b and b!=g]
        case=[]
        for j in range(r.randrange(2,14)):
            if i%3==0:
                s,b=r.randrange(1,X+1),0
            else:
                s,b=r.choice(options)
            caps=[r.getrandbits(n)&~s for _ in range(r.randrange(1,4))]
            if i%3==2:
                caps[0] |= b
            case.append((s,tuple(caps)))
        yield case,1

def test(n,cases):
    m=catalogue(n)
    alltrees=(1<<len(trees((1<<n)-1)))-1
    totals=Counter()
    for case,num in cases:
        def ok(j,b):return any(b&~c==0 for c in case[j][1])
        cols=[s for s,c in case]
        T=alltrees
        for j,s in enumerate(cols):
            valid=0
            for loss,bits in m[s].items():
                if ok(j,loss):valid |= bits
            T &= valid
        result=solve(n,cols,ok)
        totals['labelled']+=num
        totals['tests']+=1
        if all(len(c)==1 for _,c in case):
            totals['labelled_single_mask']+=num
        if not T:
            assert result is None,(case,result)
            continue
        totals['feasible']+=1
        totals['feasible_labelled']+=num
        losses,forced,blocks=result
        assert forced==[i for i,s in enumerate(cols) if not T&m[s][0]]
        dp=[T]
        for s in cols:
            dp=[T]+[(a&m[s][0])|b for a,b in zip(dp,dp[1:]+[0])]
        assert sum(b==0 for b in losses)==max(i for i,v in enumerate(dp) if v)
        for group in blocks:
            for i in group:
                for j in group:
                    if i!=j:assert not T&m[cols[i]][0]&m[cols[j]][0]
    print(n,dict(totals),flush=True)

if __name__=='__main__':
    test(4,exhaustive())
    for n in range(5,9):
        test(n,randomcases(n))
