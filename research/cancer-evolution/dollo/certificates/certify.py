"""Solver for weighted lost cells. Only successful dual matches produce certificates."""
from itertools import combinations
from constrained import close,initial,parts
from dual import reduce_graph
from audit import verify

def oracle(n,cols,cells):
    bans=[0]*len(cols)
    for j,i in cells:bans[j]|=1<<i
    def allowed(j,b):return not b&bans[j]
    h=initial(n,cols)
    while True:
        siblings=next((x for x in parts(h).values() if len(x)>=3),None)
        if siblings is None:
            return [min((a for a in h if a&s==s),key=int.bit_count)^s for s in cols],None
        for a,b in combinations(siblings,2):
            new=close(h,a|b,cols,allowed)
            if new is not None:
                h=new
                break
        else:return None,siblings

def certify(n,cols,w):
    if not all(cols):raise ValueError('use nonempty supports')
    witness,bad=oracle(n,cols,[])
    if bad:
        cert={'impossible':bad}
        verify(n,cols,w,cert)
        return cert
    no=[]
    cells=[]
    for j,s in enumerate(cols):
        for i in range(n):
            if s>>i&1 or not w[j][i]:continue
            u=(j,i)
            _,bad=oracle(n,cols,[u])
            if bad:no.append(([u],bad))
            else:cells.append(u)
    price=[w[j][i] for j,i in cells]
    edges=[0]*len(cells)
    proofs={}
    for a,b in combinations(range(len(cells)),2):
        p=(cells[a],cells[b])
        _,bad=oracle(n,cols,p)
        if bad:
            edges[a]|=1<<b
            edges[b]|=1<<a
            proofs[a,b]=bad
    answer=reduce_graph(edges,price)
    if answer is None:return None
    keep,groups=answer
    loss,bad=oracle(n,cols,[cells[i] for i in keep])
    if bad:return None
    used={p for value,group in groups for p in combinations(sorted(group),2)}
    no.extend(([cells[i],cells[j]],proofs[i,j]) for i,j in sorted(used))
    cert={'cost':sum(w[j][i] for j,b in enumerate(loss) for i in range(n) if b>>i&1),
          'loss':loss,'no':no,'groups':[(v,[cells[i] for i in group]) for v,group in groups]}
    verify(n,cols,w,cert)
    return cert
