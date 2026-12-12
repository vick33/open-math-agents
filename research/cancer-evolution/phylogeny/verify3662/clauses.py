from itertools import combinations
def clauses(n,ds):
 for i,d,j in combinations(range(n),3):
    if d not in ds:continue
    V=range(i,d)
    W=range(d+1,j+1)
    yield (i,d,j), [frozenset((w,i) for w in W),frozenset((v,j+1) for v in V),frozenset([(w,v+1) for w in W for v in V]+[(v,w) for w in W for v in V])]
def proof(n,ds):
    rules=list(clauses(n,ds))
    checks=0
    def search(gaps):
        nonlocal checks
        checks+=1
        best=None
        for key,options in rules:
            if any(o<=gaps for o in options):continue
            children=[]
            for o in options:
                z=gaps|o
                if all(sum(1 for x,y in z if x==j)<=2 for j in range(n)):
                    children.append(z)
            if not children:return False
            if best is None or (len(children),-sum(map(len,children)))<best[0]:
                best=((len(children),-sum(map(len,children))),children)
        if best is None:return True
        return any(search(c) for c in best[1])
    v=search(frozenset())
    return v,checks
if __name__=='__main__':
    for d in (5,6):
        for n in range(d,d+3):
            vals=[proof(n,ds) for ds in combinations(range(1,n-1),d-2)]
            print(d,n,vals,flush=True)
