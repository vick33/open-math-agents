"""Cross-check the pruned generator against a separate ordering through k=5."""
from quotient import *
from itertools import permutations

def canon(s,q):
    # Stable refinement with invariant color names gives a unique cell ordering.
    c=[0]*len(s)
    for _ in s:
        sig=[]
        for i,row in enumerate(q):
            a=[0]*(max(c)+1)
            for x,y in zip(row,c):a[y]+=x
            sig.append((c[i],*a))
        types=sorted(set(sig))
        c=[types.index(v) for v in sig]
    assert len(set(c))==len(s)
    order=sorted(range(len(s)),key=c.__getitem__)
    return tuple((s[i],*(q[i][j] for j in order)) for i in order)

def read(name):
    v=set()
    for line in open(name):
        s,q,r=json.loads(line)
        if len(s)>5:break
        v.add(canon(s,q))
    return v
a=read('keep')
b=read('keepfast')
assert a==b
print('Distinct surviving quotients through 5 cells:',len(a))
