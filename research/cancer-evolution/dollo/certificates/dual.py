"""Weighted two-pair contractions, producing a checkable upper bound on savings."""
from itertools import combinations

def pair(adj):
    for x,y in combinations(adj,2):
        if y in adj[x]:continue
        cut=adj[x]&adj[y]
        seen={x}
        todo=[x]
        while todo and y not in seen:
            step=adj[todo.pop()]-cut-seen
            todo.extend(step)
            seen.update(step)
        if y not in seen:return x,y
    return None

def reduce_graph(g,price):
    active={i for i,w in enumerate(price) if w>0}
    adj={i:{j for j in active if j!=i and not g[i]>>j&1} for i in active}
    w=dict(enumerate(price))
    members={i:[i] for i in active}
    history=[]
    while any(len(N)!=len(adj)-1 for N in adj.values()):
        p=pair(adj)
        if p is None:return None
        x,y=p
        if w[x]<w[y]:x,y=y,x
        history.append((x,y,set(adj[x]),set(adj[y])))
        # y inherits both neighborhoods. x retains residual weight.
        members[y]=members[y]+members[x]
        for j in adj[x]|{x}:
            adj[j].add(y)
            adj[y].add(j)
        w[x]-=w[y]
        if not w[x]:
            for j in adj.pop(x):adj[j].remove(x)
    selected=set(adj)
    groups=[(w[j],members[j]) for j in adj]
    for x,y,nx,ny in reversed(history):
        rest=selected-{x,y}
        if x in selected or (y in selected and rest<=nx):
            selected=rest|{x}
        elif y in selected:
            assert rest<=ny
    assert sum(price[j] for j in selected)==sum(v for v,_ in groups)
    return selected,groups
