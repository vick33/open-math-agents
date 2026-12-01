from pathlib import Path
import runpy,json
from itertools import permutations
d=Path(__file__).parent
gs=json.loads((d/'quartic-base-data.json').read_text())
edge_orbits=runpy.run_path(str(d/'beauty-quartic-orbits-retry.py'))['edge_orbits']
five=runpy.run_path(str(d/'quartic-base.py'))['cycles']
def canonical(w):
    variants=[]
    for a in [w,[-x for x in reversed(w)]]:
        for i in range(len(a)):
            t=[]
            for x in a[i:]+a[:i]:
                if t and t[-1]==-x:t.pop()
                else:t.append(x)
            while len(t)>=2 and t[0]==-t[-1]:t=t[1:-1]
            variants.append(tuple(t))
    return min(variants,key=lambda v:(len(v),v)) if variants else ()
def make(name,g,R):
    n=len(R);e=[tuple(v) for v in g['edges']];o=edge_orbits(e,R)
    assert sorted(tuple(sorted(t)) for a in o for t in a)==sorted(e)
    vert=[-1]*n;num=0
    for v in range(n):
        if vert[v]>=0:continue
        u=v
        while vert[u]<0:vert[u]=num;u=R[u]
        assert u==v
        num+=1
    assert all(len(a)==n//num and a[1:]+a[:1]==[(R[u],R[v]) for u,v in a] for a in o)
    forest=list(range(num));ch=[];direct={}
    def f(j):
        while j!=forest[j]:j=forest[j]
        return j
    for i,orbit in enumerate(o):
        u,v=orbit[0];a,b=f(vert[u]),f(vert[v])
        if a==b:ch.append(i)
        else:forest[a]=b
        for u,v in orbit:direct[u,v]=i+1;direct[v,u]=-i-1
    def val(t):
        j=abs(t)-1
        return (1 if t>0 else -1)*(ch.index(j)+1) if j in ch else 0
    words=set()
    for c in five(n,e,5):
        cycle=[t for i,t in enumerate(e) if c>>i&1]
        a,b=cycle.pop(0);w=[val(direct[a,b])];u=b
        while u!=a:
            ed=next(t for t in cycle if u in t);cycle.remove(ed)
            v=ed[1] if u==ed[0] else ed[0]
            w.append(val(direct[u,v]));u=v
        assert not cycle
        words.add(canonical([t for t in w if t]))
    assert all(words)
    dim=len(ch)
    def score(p):
        return tuple(sum(all(abs(v) in p[:k] for v in w) for w in words) for k in range(1,dim))
    order=max(permutations(range(1,dim+1)),key=score)
    def reorder(v):return (1 if v>0 else -1)*(1+order.index(abs(v))) if v else 0
    with (d/('quartic-rotation-'+name+'.txt')).open('w') as fobj:
        print(n,num,len(e),dim,len(words),file=fobj)
        print(*vert,file=fobj)
        for u,v in e:print(u,v,reorder(val(direct[u,v])),file=fobj)
        for w in sorted(words):print(len(w),*[reorder(t) for t in w],file=fobj)
    print(name,'orbits',len(o),'variables',dim,'pentagon words',len(words),'ordered-prefix constraints',score(order))
R1=[(v//7)*7+(v+1)%7 for v in range(21)]
g=gs['dodeca'][0];blocks=list(map(set,g['blocks']))
R2=[v//10*10+(v+2)%10 for v in range(20)]
R2+= [20+blocks.index({R2[v] for v in S}) for S in blocks]
make('brinkmann',gs['brinkmann'],R1)
make('dodeca',g['representative'],R2)
