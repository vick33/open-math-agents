"""An independent bit-parallel prefix enumeration and parsimony audit for #3898."""
from collections import Counter
import json
from pathlib import Path
import sys
from time import monotonic

def topologies(rows,skip):
    drop=-1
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
    # Reconstruct each topology via the least bit in the first child.
    active=[mask for mask,w in ways.items() if w]
    def enum(v):
        if not v&(v-1):
            yield order[v.bit_length()]
            return
        fst=v&-v
        for s in active:
            if s&fst and s&v==s and ways.get(v^s,0):
                for left in enum(s):
                    for right in enum(v^s):
                        yield (left,right)
    trees=[(order[0],root) for root in enum(full)]
    assert len(trees)==q
    return trees


ONES=sum(1<<(4*j) for j in range(500))
def allrep(tree,col):
    # For every oriented edge, the cheapest label set and cost on its side.
    down={}
    def merge(a,b):
        x,u=a
        y,v=b
        return (x&y or x|y,u+v+int(not x&y))
    def visit(t):
        if isinstance(t,int):
            ans=(1<<col[t],0)
        else:
            ans=merge(visit(t[0]),visit(t[1]))
        down[t]=ans
        return ans
    score=visit(tree)[1]
    assert score>5
    def back(t,parent):
        if isinstance(t,int):
            if parent[1]==5 and col.count(col[t])>1:
                assert not (parent[0]&(1<<col[t]))
                for s in range(1,7):
                    if (parent[0]>>s)&1:yield (t,s)
            return
        a,b=t
        yield from back(a,merge(parent,down[b]) if parent is not None else down[b])
        yield from back(b,merge(parent,down[a]) if parent is not None else down[a])
    return score,list(back(tree,None))
def analyze(rows,expected=None):
    n=len(rows)
    C=list(zip(*rows))
    totals={}
    scores=Counter()
    for j,c in enumerate(C):
        trees=topologies(rows,j)
        if expected:assert len(trees)==expected[j]
        for t in trees:
            score,rep=allrep(t,c)
            scores[score]+=1
            for i,s in rep:
                assert c.count(c[i])>=2
                d=totals.setdefault((i,j),Counter())
                d[s]+=1
    print(n,'omitted scores',scores,'cells',len(totals),'edits',sum(len(v) for v in totals.values()), 'trees with edits',sum(sum(v.values()) for v in totals.values()),flush=True)
    for k in (0,1):print(['per taxon','per column'][k],Counter(Counter(v[k] for v in totals).values()),flush=True)
    print('types',Counter((C[j][i],s) for (i,j),d in totals.items() for s in d))
    print('repair tree counts',Counter(num for d in totals.values() for num in d.values()))
    return [[i,j,C[j][i],sorted(d.items())] for (i,j),d in sorted(totals.items())]
if __name__=='__main__':
    data=json.loads(Path('windows.log').read_text(encoding='utf-8-sig').splitlines()[-2])
    report=analyze(data['matrix'],data['column_counts'])
    Path('alledits.json').write_text(json.dumps(report))
    print('first 24',report[:24],'last 10',report[-10:])

