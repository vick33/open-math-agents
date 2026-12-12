"""Minimum-cost lost cells under a given budget, using the three-request bound."""
from constrained import display
from recognize import check,initial

def within(n, columns, budget, weight=None, base=lambda j,b:True):
    """Return (cost,losses) of one display within budget, or None.
    Nonempty columns only. Weight(j,row) must be a positive integer.
    """
    cols=list(columns)
    initial(n,cols)
    if not all(cols):raise ValueError("use nonempty supports")
    if weight is None:weight=lambda j,i:1
    cells=[(j,i) for j,s in enumerate(cols) for i in range(n) if not s>>i&1]
    costs=[weight(j,i) for j,i in cells]
    if any(type(w)!=int or w<1 for w in costs):raise ValueError("positive integers only")
    def attempt(active):
        forbidden=[0]*len(cols)
        for t in active:
            j,i=cells[t]
            forbidden[j]|=1<<i
        return display(n,cols,lambda j,b: not (b&forbidden[j]) and base(j,b))
    if attempt(()) is None:return None
    # Use an explicit stack and recompute the cost bound at each node.
    stack=[(set(range(len(cells))),budget)]
    while stack:
        active,left=stack.pop()
        if left<0:continue
        tree=attempt(active)
        if tree is not None:
            losses=[min((a for a in tree if s&a==s),key=int.bit_count)^s for s in cols]
            price=sum(w for (j,i),w in zip(cells,costs) if losses[j]>>i&1)
            assert price<=budget-left and check(n,cols,(True,losses))
            assert all(base(j,b) for j,b in enumerate(losses))
            return price,losses
        if not left:continue
        conflict=active.copy()
        for t in sorted(active):
            if attempt(conflict-{t}) is None:
                conflict.remove(t)
        assert 1<=len(conflict)<=3
        for t in sorted(conflict):
            if costs[t]<=left:stack.append((active-{t},left-costs[t]))
    return None

def minimum(n, columns, budget, weight=None, base=lambda j,b:True):
    """Optimize within the budget using the monotone feasibility test."""
    cols=list(columns)
    def opt(k):return within(n,cols,k,weight,base)
    best=opt(budget)
    if best is None:return None
    lo=-1
    while lo+1<best[0]:
        mid=(lo+best[0])//2
        trial=opt(mid)
        if trial is None:lo=mid
        else:best=trial
    return best
