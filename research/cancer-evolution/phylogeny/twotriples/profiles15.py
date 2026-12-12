"""Audit covered-table gap profiles with all five ordinary columns saturated."""
from itertools import product,combinations,permutations
from sat15 import patterns
from collections import Counter
def raw(n):
    # Assign the two or fewer excess gaps by incidences of non-singleton rows.
    profiles=set()
    options=[a for k in (0,2,3) for a in combinations(range(6),k)]
    for x,y in product(options,repeat=2):
        Q=tuple(sorted(q for q in (x,y) if q))
        used=Counter(t for q in Q for t in q)
        deficits=[3-used[i] for i in range(5)]
        singles=n-len(Q)-sum(deficits)
        if singles>=0 and singles+used[5]<=2:profiles.add(Q)
    return profiles
def audit(n,patterns):
    observed=set()
    for Q in patterns:
        family={tuple(sorted(tuple(sorted(p[i] for i in q)) for q in Q)) for v in permutations(range(5)) for p in (v+(5,),)}
        assert not observed.intersection(family)
        observed.update(family)
    assert observed==raw(n)
    print(n,len(observed),len(patterns))
if __name__=='__main__':
    audit(17,[()])
    audit(16,[(),((4,5),),((0,4),)])
    cases=[]
    for Q,holes in patterns():
        assert sorted(q for q in holes if len(q)>1)==list(Q)
        counts=Counter(i for q in holes+[(4,)] for i in q)
        assert all(counts[i]==3 for i in range(5)) and counts[5]<=2
        cases.append(Q)
    audit(15,cases)
