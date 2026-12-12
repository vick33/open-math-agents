"""Minimum total cost of lost zero cells via desk note 3684.
Build the graph in polynomial time, then solve exact weighted vertex cover.
The latter step uses exponential branching in general. No perfectness assumed.
"""
from constrained import display
from recognize import check,initial

def build(n,columns):
    cols=list(columns)
    initial(n,cols)
    if not all(cols):
        raise ValueError('use nonempty supports')
    def realizable(*cells):
        masks=[0]*len(cols)
        for j,i in cells:masks[j]|=1<<i
        return display(n,cols,lambda j,b:not b&masks[j]) is not None
    if not realizable():return None
    forced=[]
    vertices=[]
    for j,s in enumerate(cols):
        for i in range(n):
            if s>>i&1:continue
            u=(j,i)
            (vertices if realizable(u) else forced).append(u)
    g=[0]*len(vertices)
    for i,x in enumerate(vertices):
        for j in range(i):
            if not realizable(x,vertices[j]):
                g[i]|=1<<j
                g[j]|=1<<i
    return tuple(forced),tuple(vertices),tuple(g)

def bits(mask):
    while mask:
        low=mask&-mask
        yield low.bit_length()-1
        mask^=low

def minimum_cover(g,w):
    # Return cost and mask. Dropping isolated vertices and splitting components
    # keep the branching small on the examples. Use a stack to avoid recursion depth.
    dep={}
    result={0:(0,0)}
    full=(1<<len(g))-1
    stack=[full]
    while stack:
        m=stack[-1]
        if m in result:
            stack.pop()
            continue
        if m in dep:
            a,b,u,v=dep[m]
            ca,ma=result[a]
            cb,mb=result[b]
            if u is None:
                result[m]=(ca+cb,ma|mb)
            else:
                result[m]=min((ca+sum(w[i] for i in bits(u)),ma|u),
                              (cb+sum(w[i] for i in bits(v)),mb|v))
            continue
        x=max(bits(m),key=lambda i:(g[i]&m).bit_count())
        if not g[x]&m:
            result[m]=(0,0)
            continue
        seen=front=1<<x
        while front:
            neighbors=0
            for i in bits(front):neighbors |= g[i]
            front=neighbors&m&~seen
            seen|=front
        if seen!=m:
            a,b,u,v=seen,m^seen,None,None
        else:
            u,v=1<<x,g[x]&m
            a,b=m^u,m^(u|v)
        dep[m]=(a,b,u,v)
        stack.extend((a,b))
    return result[full]

def optimize(n,columns,graph,weight=lambda j,i:1):
    """Reuse build(n,columns) for each cost scenario with the same columns."""
    if graph is None:return None
    forced,vertices,g=graph
    w=[weight(*u) for u in vertices]
    base=[weight(*u) for u in forced]
    if any(type(x)!=int or x<0 for x in w+base):
        raise ValueError('nonnegative integer costs only')
    value,cover=minimum_cover(g,w)
    forbidden=[0]*len(columns)
    for a,(j,i) in enumerate(vertices):
        if not cover>>a&1:
            forbidden[j]|=1<<i
    t=display(n,columns,lambda j,b:not b&forbidden[j])
    assert t is not None
    loss=[min((a for a in t if a&s==s),key=int.bit_count)^s for s in columns]
    assert check(n,columns,(True,loss))
    total=sum(weight(j,i) for j,b in enumerate(loss) for i in bits(b))
    assert total==value+sum(base)
    return total,loss
