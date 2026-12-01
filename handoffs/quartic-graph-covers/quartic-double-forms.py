from itertools import combinations
from pathlib import Path
import runpy,json
d=Path(__file__).parent
gs=json.loads((d/'quartic-base-data.json').read_text())
def create(name,g):
    n=g['n'];edges=g['edges'];adj=[[] for _ in range(n)];mask=[0]*n;dsu=list(range(n));ch=[]
    def f(i):
        while i!=dsu[i]:i=dsu[i]
        return i
    for i,(u,v) in enumerate(edges):
        adj[u].append((v,i));adj[v].append((u,i));mask[u]|=1<<v;mask[v]|=1<<u
        if f(u)==f(v):ch.append(i)
        else:dsu[f(u)]=f(v)
    rules=[]
    def inspect(S):
        if any(not (S>>i&1 or S&mask[i]) for i in range(n)):return
        seen=0;rows=[]
        while seen|S != (1<<n)-1:
            left=((1<<n)-1) & ~(S|seen);root=(left&-left).bit_length()-1
            lifted={root:0};stack=[root];cycles=set()
            while stack:
                v=stack.pop();seen|=1<<v
                for w,e in adj[v]:
                    if S>>w&1:continue
                    if w not in lifted:lifted[w]=lifted[v] ^ (1<<e);stack.append(w)
                    else:
                        c=lifted[w]^lifted[v]^(1<<e)
                        if c:cycles.add(c)
            if any(c.bit_count()%2 for c in cycles):
                for C in cycles:rows.append((sum(((C>>e)&1)<<i for i,e in enumerate(ch)),C.bit_count()%2))
        assert rows
        rules.append((S,sorted(rows,key=lambda x:(-x[1],x[0]))))
    def independent(S,opts):
        if not opts:inspect(S);return
        bit=opts&-opts;i=bit.bit_length()-1
        independent(S,opts^bit);independent(S|bit,(opts^bit)&~mask[i])
    independent(0,(1<<n)-1)
    rules.sort(key=lambda t:(len(t[1]),t[0]))
    with (d/('quartic-double-'+name+'.txt')).open('w') as fobj:
        print(n,len(edges),len(ch),len(rules),file=fobj)
        for i,(u,v) in enumerate(edges):print(u,v,ch.index(i) if i in ch else -1,file=fobj)
        for S,rows in rules:print(S,len(rows), *[x for p in rows for x in p],file=fobj)
    print(name,len(rules),'minimal codim',len(rules[0][1]))
create('brinkmann',gs['brinkmann']);create('dodeca',gs['dodeca'][0]['representative'])
