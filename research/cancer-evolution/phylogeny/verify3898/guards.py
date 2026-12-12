"""Check the exact two-position proof on the candidate and count repairs independently."""
import sys
from collections import Counter
from run import instance
from edgeaudit import slots, repairs, paths
from alledits import topologies

def requirements(h,reflect):
    a=[3*j for j in range(h+1)]
    b=[t+1 for t in a]
    c=[t+2 for t in a]
    if reflect:
        a,b,c=a[::-1],[c[-1]]+b[:0:-1],c[-2::-1]+[b[0]]
    def idx(i):return 2*h+1-i if reflect else i
    yield idx(0),{a[0],b[0]},{c[0],b[1]},[]
    for j in range(h):
        yield idx(2*j+1),{a[j],c[j]},{b[j+1],c[j+1]}|({b[j+2]} if j+1<h else set()),[]
        guards=({b[0]} if j==0 else {c[j-2],c[j-1]} if j==h-1 else {b[0],c[j-1]})
        yield idx(2*j+2),{c[j],a[j+1]},{b[j+1]},[guards]
    yield idx(2*h+1),{a[h],c[h]},set(),[{c[h-2],c[h-3]},{b[h],c[h-1]}]

def check(p,enumerate_all=False):
    C,_=instance(p)
    n=3*(2*p+1)
    expected={(i,k) for i in range(n) for k in slots(i,n)}
    forced=[]
    for rev in (False,True):
        used=set()
        records=list(requirements(2*p,rev))
        assert sorted(k for k,*_ in records)==list(range(len(C)))
        for k,link,must,choices in records:
            assert len(link)==2 and all(C[k][i]==1 for i in link)
            guard=must.union(*choices)
            states={C[k][i] for i in guard}
            assert len(states)==1 and states<={2,3}, (p,rev,k,guard,states)
            assert all(len(opts-guard)==0 for opts in choices)
            # A single erasure spoils this proof only if it hits a link, a
            # mandatory guard taxon, or the sole option of an alternative.
            used.update((i,k) for i in link|must)
            for opts in choices:
                assert opts
                if len(opts)==1:used.add((next(iter(opts)),k))
        forced.append(used)
    assert forced[0]&forced[1]==expected,(p,(forced[0]&forced[1])^expected)
    print('p',p,'rows',n,'possible cells',len(expected),end=' ')
    if enumerate_all:
        counts=Counter()
        trees=0
        m=list(zip(*C))
        for k,col in enumerate(C):
            for t in topologies(m,k):
                trees+=1
                for i,s in repairs(col,paths(t,n)):
                    counts[i,k,s]+=1
        assert {(i,k) for i,k,s in counts}==expected
        print('trees',trees,'substitutions',len(counts),'multiplicities',sorted(Counter(counts.values()).items()),end='')
    print(flush=True)
if __name__=='__main__':
    for p in [*range(4,27),30,50,100]:
        check(p,p<=12 or p==17 or p==26)

