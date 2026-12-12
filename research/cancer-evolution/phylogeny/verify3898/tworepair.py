"""Two fixed repairs per taxon for all parameters, with the compression argument in double.txt."""
from edgeaudit import slots,fromparent,hull,good
from run import instance
from collections import Counter

def replacements(i,h):
    j,r=divmod(i,3)
    if r==0:return [2,2] if j<h else [3,3]
    if r==1:return [1,1] if j else [2,1]
    if j==h:return [1,3]
    return [3 if j else 2,2 if j<h-1 else 3]

def verify(p):
    C,T=instance(p)
    n=3*(2*p+1)
    pairs=[]
    for i in range(n):
        for j,s in zip(slots(i,n),replacements(i,2*p)):
            c=C[j].copy()
            assert c[i]!=s and 1<=s<=3 and c.count(c[i])>=2
            c[i]=s
            assert len(set(c))==6
            paths=fromparent(T[j],n)
            assert good([hull(paths[t] for t,v in enumerate(c) if v==z) for z in range(1,7)]),(p,i,j,s)
            pairs.append((i,j))
    assert len(set(pairs))==2*n and set(j for i,j in pairs)==set(range(len(C)))
    assert Counter(Counter(j for i,j in pairs).values())=={2:2,3:len(C)-4,4:2}
    print('parameter',p,'rows',n,'distinct repaired cells',len(pairs),flush=True)
if __name__=='__main__':
    for p in [*range(4,26),26,50,100]:verify(p)

