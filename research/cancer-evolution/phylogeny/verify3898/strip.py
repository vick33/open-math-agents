"""Determine forced splits in a finite interior strip."""
from run import displays
def edges(rows):
    n=len(rows)
    def code(row):
        return sum(1<<(4*j+c-1) for j,c in enumerate(row) if 1<=c<=3)
    words=[code(row) for row in rows]
    low=sum(1<<(4*j) for j in range(len(rows[0])))
    state=[(words[0],0,0)]
    for i,w in enumerate(words[1:],1):
        bit=1<<i
        nxt=[]
        for a,b,v in state:
            c=(a|w)&b
            if not (c & ((c>>1)|((c>>2)&low))):nxt.append((a|w,b,v))
            c=a&(b|w)
            if not (c & ((c>>1)|((c>>2)&low))):nxt.append((a,b|w,v|bit))
        state=nxt
    clusters={v for a,b,v in state if v}
    full=(1<<n)-2
    ways={}
    must={}
    for v in sorted(clusters,key=int.bit_count):
        if not v&(v-1):
            ways[v]=1
            must[v]=set()
        else:
            left=[s for s in ways if s&v==s and s&(v&-v) and (s^v) in ways]
            if left:
                ways[v]=sum(ways[s]*ways[v^s] for s in left)
                must[v]={v}|set.intersection(*(must[s]|must[v^s] for s in left))
    return ways[full],must[full]

def local():
    # 2 exterior left, 5 groups, 2 exterior right
    n=19
    a=[3*j+2 for j in range(5)]
    b=[i+1 for i in a]
    c=[i+2 for i in a]
    C=[]
    def add(*blocks):
        col=[0]*n
        for s,B in enumerate(blocks,1):
            for i in B:
                assert not col[i]
                col[i]=s
        C.append(col)
    for i in (1,2):
        add([a[i],c[i]],range(c[i-1]),range(b[i+1],n))
        add([c[i],a[i+1]],[*range(a[i]),b[i],b[i+1]],set(range(a[i+2],n))-{b[i+2]})
        add([c[i-1],a[i]],[c[i],b[i+1]])
    trees,S=edges(list(zip(*C)))
    P=lambda k:((1<<n)-1)^((1<<k)-1)
    cuts=[P(b[1]+1),P(a[2]+1),P(b[2]+1),(1<<c[1])|(1<<a[2])]
    print('trees',trees,'forced masks',sorted(S),'required',cuts)
    assert trees==2205225 and set(cuts)<=S
    # Second implementation, using run.py's direct propagation. Gaps are
    # labelled 4, 5 and 6; an unrestricted quartet needs all other leaves
    # as separate singletons, so convert gaps instead to unique bit masks.
    import inspect, run
    from types import FunctionType
    context=dict(vars(run))
    context['blocks']=lambda col:tuple(sum(1<<i for i,v in enumerate(col) if v==s) for s in set(col)-{0} if col.count(s)>=2)
    counter=FunctionType(displays.__code__,context)
    assert counter(C)==trees
    for v in cuts:
        result=counter(C+[[1+((v>>i)&1) for i in range(n)]])
        assert result==trees
        print('count with extra split',v,result)
if __name__=='__main__':local()

