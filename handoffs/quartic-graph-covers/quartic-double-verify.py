from pathlib import Path
import json
d=Path(__file__).parent
def basis(rows):
    # Low-pivot reduced equations, with the constant term stored at bit zero.
    piv={}
    def simplify(z):
        for p in sorted(piv):
            if z>>p&1:z^=piv[p]
        return z
    for raw in rows:
        z=simplify(raw)
        if z==1:return None
        if not z:continue
        p=(z&~1 & -(z&~1)).bit_length()-1
        for t in piv:
            if piv[t]>>p&1:piv[t]^=z
        piv[p]=z
    return tuple(piv[p] for p in sorted(piv))
def entails(space,row):
    for v in space:
        p=(v&~1 & -(v&~1)).bit_length()-1
        if row>>p&1:row^=v
    return row==0
def verify(name):
    stream=iter(map(int,(d/('quartic-double-'+name+'.txt')).read_text().split()));n,m,k,num=(next(stream) for _ in range(4))
    edges=[tuple(next(stream) for _ in range(3)) for i in range(m)]
    tree=json.loads((d/('quartic-double-tree-'+str(n)+'.json')).read_text())
    adj=[[] for _ in range(n)];rules=[]
    for u,v,c in edges:adj[u].append((v,c));adj[v].append((u,c))
    for j in range(num):
        S,r=next(stream),next(stream)
        eqs=[(next(stream)<<1)+next(stream) for i in range(r)];space=basis(eqs);assert space is not None
        assert all(not(S>>u&1 and S>>v&1) for u,v,c in edges)
        # Present a valid two-coloring of each remaining lifted component as an affine function.
        # The edge (u,t)-(v,t+e) is proper if color(u,t)+color(v,t+e)=1 modulo 2.
        remaining={v for v in range(n) if not(S>>v&1)}
        while remaining:
            root=max(remaining);remaining.remove(root);queue=[root];path={root:0};par={root:0};bip=True;es=[]
            for u in queue:
                for v,c in reversed(adj[u]):
                    if S>>v&1:continue
                    gain=0 if c<0 else (1<<(c+1))
                    if u<v:es.append((u,v,gain))
                    if v not in path:
                        path[v]=path[u]^gain;par[v]=1-par[u];queue.append(v);remaining.remove(v)
                    elif par[v]==par[u]:bip=False
            if bip:assert all(par[u]!=par[v] for u,v,gain in es)
            else:
                for u,v,gain in es:
                    assert entails(space,path[u]^path[v]^gain^(1^par[u]^par[v]))
        rules.append(eqs)
    nodes=0
    def check(node,rows):
        nonlocal nodes
        nodes+=1
        space=basis(rows);assert space is not None
        kind=node[0]
        if kind=='remainder':
            assert entails(space,0) and all(entails(space,1<<(i+1)) for i in range(k))
            return 1
        r=rules[node[1]]
        if kind=='covered':
            assert all(entails(space,z) for z in r);return 0
        assert kind=='branch'
        partition,sub=node[2],node[3]
        assert basis(rows+partition)==basis(rows+r) and basis(rows+r) is not None and len(sub)==len(partition)
        acc=rows[:];bad=0
        for cut,child in zip(partition,sub):
            bad+=check(child,acc+[cut^1]);acc.append(cut)
        return bad
    assert check(tree['tree'],[])==1
    print(name,'all',num,'stable sets and explicit lift colorings certified; partition nodes',nodes,'only uncovered normalized voltage is zero')
verify('brinkmann');verify('dodeca')
