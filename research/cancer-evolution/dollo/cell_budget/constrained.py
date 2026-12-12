"""Constrained rooted 1-Dollo. Each nonempty column is a positive support mask.
The callback ok(j, B) tests a loss mask for column j. It must be hereditary.
All-zero columns are handled separately as described in README.md.
"""
from itertools import combinations
from recognize import crosses, initial, parts, check
from minloss import independent_and_cover

def close(base, seed, columns, ok):
    if seed in base:
        return base
    tree = list(base)
    if any(crosses(seed,a) for a in base):
        return None
    tree.append(seed)
    p = len(base)
    while p < len(tree):
        a = tree[p]
        p += 1
        for j,s in enumerate(columns):
            if not crosses(a,s):
                continue
            loss = a & ~s
            if not ok(j,loss):
                return None
            for b in (a | s, loss):
                if b not in tree:
                    if any(crosses(b,t) for t in tree):
                        return None
                    tree.append(b)
    return tree

def display(n, columns, ok, base=None):
    if any(not s for s in columns):
        raise ValueError('handle zero columns separately')
    if not all(ok(j,0) for j in range(len(columns))):
        return None
    h = initial(n,columns) if base is None else list(base)
    rejected = set()
    while True:
        siblings = next((v for v in parts(h).values() if len(v)>2), None)
        if siblings is None:
            return h
        for x,y in combinations(siblings,2):
            if (x,y) in rejected:
                continue
            new = close(h,x|y,columns,ok)
            if new is not None:
                h = new
                break
            rejected.add((x,y))
        else:
            return None

def solve(n, columns, ok):
    """Return None if infeasible, else optimal losses, forced indices, clique partition."""
    cols = list(columns)
    witness = display(n,cols,ok)
    if witness is None:
        return None
    base = initial(n,cols)
    h = [close(base,s,cols,ok) for s in cols]
    forced = [j for j,t in enumerate(h) if t is None]
    graph = {j:set() for j,t in enumerate(h) if t is not None}
    for i,j in combinations(graph,2):
        if any(crosses(a,cols[j]) for a in h[i]):
            graph[i].add(j)
            graph[j].add(i)
    independent, blocks = independent_and_cover(graph)
    joint = set(base)
    for i in independent:
        joint.update(h[i])
    # Project onto complete blocks. A representative alone can overcharge a loss.
    tree = joint.copy()
    for children in parts(joint).values():
        for d in witness:
            image = sum(c for c in children if c & d == c)
            if image:
                tree.add(image)
    losses = [min((a for a in tree if s & a == s),key=int.bit_count)^s for s in cols]
    assert check(n, cols, (True,losses))
    assert all(ok(j,b) for j,b in enumerate(losses))
    assert {j for j,b in enumerate(losses) if not b}==independent
    assert len(blocks)==len(independent)
    return losses,forced,blocks

def optimize(n, columns, ok, exact_gain=True):
    """Include zero columns. Optional gain lets zero supports be identically absent."""
    cols=list(columns)
    initial(n,cols)
    indices=[i for i,s in enumerate(cols) if s]
    losses=[0]*len(cols)
    forced=[]
    for i,s in enumerate(cols):
        if s:
            continue
        if not exact_gain:
            if not ok(i,0):
                return None
            continue
        losses[i]=next((1<<j for j in range(n) if ok(i,1<<j)),0)
        if not losses[i]:
            return None
        forced.append(i)
    result=solve(n,[cols[i] for i in indices],lambda j,b:ok(indices[j],b))
    if result is None:
        return None
    outcome,which,blocks=result
    for i,b in zip(indices,outcome):
        losses[i]=b
    forced.extend(indices[j] for j in which)
    blocks=[[indices[j] for j in block] for block in blocks]
    if not exact_gain:
        blocks.extend([i] for i,s in enumerate(cols) if not s)
    assert sum(map(bool,losses))==len(cols)-len(blocks)
    return losses,sorted(forced),blocks

def minimax(n, columns, cost, ok=lambda i,b:True, exact_gain=True):
    """Minimize the largest nonnegative integer column cost, then loss count.
    Each cost must be monotone under inclusion on its column's zero positions.
    """
    cols=list(columns)
    initial(n,cols)
    full=(1<<n)-1
    hi=max((cost(j,full^s) for j,s in enumerate(cols)),default=0)
    def attempt(bound):
        return optimize(n,cols,lambda j,b:ok(j,b) and cost(j,b)<=bound,exact_gain)
    best=attempt(hi)
    if best is None:return None
    lo=-1
    while lo+1<hi:
        mid=(lo+hi)//2
        result=attempt(mid)
        if result is None:lo=mid
        else:hi,best=mid,result
    return hi,best
