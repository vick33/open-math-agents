"""An independent bit-parallel prefix enumeration and parsimony audit for #3898."""
from collections import Counter
import json
from pathlib import Path
import sys
from time import monotonic

def count(rows,skip=-1,drop=-1):
    # Use binary place values with a spacer bit
    # after each triplet. Only labels 1,2,3 can ever straddle a cut.
    k=len(rows[0])
    order=[i for i in range(len(rows)) if i!=drop]
    order.reverse()
    def code(row):
        return sum(1<<(4*j+c-1) for j,c in enumerate(row) if j!=skip and c<=3)
    words=[code(rows[i]) for i in order]
    # The rightmost taxon in input order is fixed on the left.
    state=[(words[0],0,0)]
    for i,w in enumerate(words[1:]):
        z=1<<i
        nxt=[]
        for a,b,mask in state:
            l=a|w
            r=b|w
            c=l&b
            if not (c & ((c>>1)|((c>>2)&ONES))):
                nxt.append((l,b,mask))
            c=a&r
            if not (c & ((c>>1)|((c>>2)&ONES))):
                nxt.append((a,r,mask|z))
        state=nxt
    clusters={v for a,b,v in state if v}
    # Compute the number of ordered binary trees, then divide by the two
    # choices at every internal vertex (all leaf labels distinct).
    full=(1<<(len(order)-1))-1
    assert full in clusters
    ways={}
    for v in sorted(clusters,key=int.bit_count):
        ways[v]=1 if v.bit_count()==1 else sum(w*ways.get(v^s,0) for s,w in ways.items() if s&v==s)
    q,r=divmod(ways[full],1<<(len(order)-2))
    assert not r
    return q,len(clusters)

def verify(t):
    m=t['matrix']
    n=len(m)
    k=len(m[0])
    assert (n,k)==(153,102)
    assert len(set(map(tuple,m)))==n and all(len(row)==k for row in m)
    C=list(zip(*m))
    assert len({frozenset(frozenset(i for i,s in enumerate(c) if s==x) for x in set(c)) for c in C})==k
    assert all(set(c)==set(range(1,7)) and min(c.count(s) for s in [1,2,3])>=2 and max(c.count(s) for s in [4,5,6])==1 for c in C)
    assert len(t['labels'])==len(t['parents'])==k
    scores=Counter()
    def score(c,tree):
        states=[1<<x for x in c]
        result=0
        for i,j in tree:
            a,b=states[i],states[j]
            states.append((a&b) or (a|b))
            result+=int(not a&b)
        return result
    for i,par in enumerate(t['parents']):
        assert len(par)==2*n-1 and par[-1]==-1
        assert all(j<p<len(par) for j,p in enumerate(par[:-1]))
        children=[[] for _ in par]
        for j,p in enumerate(par[:-1]):
            children[p].append(j)
        tree=children[n:]
        assert all(not x for x in children[:n]) and all(len(x)==2 for x in tree)
        it=iter(t['labels'][i])
        for j,c in enumerate(C):
            a=score(c,tree)
            if i==j:
                assert a>5
                scores[a]+=1
            else:
                assert a==5
                idx=next(it)
                assert 0<=idx<len(t['words'])
                allstates=c+tuple(map(int,t['words'][idx]))
                assert len(allstates)==len(par) and set(allstates)==set(c)
                assert sum(allstates[u]!=allstates[v] for u,v in enumerate(par[:-1]))==5
        assert next(it,None)==None
    repair=[]
    for i in range(n):
        j=2*(i//3)+(i%3!=1)
        par=t['parents'][j]
        children=[[] for _ in par]
        for u,v in enumerate(par[:-1]):children[v].append(u)
        c=C[j]
        changes=[s for s in range(1,7) if s!=c[i] and score(c[:i]+(s,)+c[i+1:],children[n:])==5]
        assert changes
        repair.append((i,j,changes))
    print('Fitch scores of omitted columns',scores,'valid repairs per designated cell',Counter(len(r[2]) for r in repair),flush=True)
    Path('repairs.json').write_text(json.dumps(repair))
    return m

ONES=sum(1<<(4*j) for j in range(200))
if __name__=='__main__':
    data=json.loads(Path('windows.log').read_text(encoding='utf-8-sig').splitlines()[-2])
    start=monotonic()
    rows=verify(data)
    trees,size=count(rows)
    assert trees==0
    print('full',trees,'permitted clusters',size,flush=True)
    for tag in ('taxon','column'):
        expected=data[tag+'_counts']
        assert len(expected)==(153 if tag=='taxon' else 102)
        totals=[]
        for i,want in enumerate(expected):
            x,total=count(rows,**{'drop' if tag=='taxon' else 'skip':i})
            assert x==want and x>0,(tag,i,x,want)
            totals.append(total)
            if x==25:print('25 displays after deleting',tag,i,'zero-based',flush=True)
        print(tag,Counter(expected),'clusters',min(totals),max(totals),round(monotonic()-start,1),flush=True)

