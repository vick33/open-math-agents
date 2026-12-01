"""Verify the finite probability certificates in the threefold single-coset sequencing theorem."""
from fractions import Fraction
import json


def initial_sets(q,m,colors):
    labels=[{j} for j in range(m)]
    result={}
    for color in sorted(set(colors)):
        nxt=labels.copy()
        for i in range(1,m):
            if colors[i%q]==color:
                result[i]=(labels[i-1],labels[i])
                nxt[i-1]=nxt[i]=labels[i-1]|labels[i]
        labels=nxt
    return result


def probability(q,s,colors):
    m=2*q+s
    assert len(colors)==q and all(colors[i]!=colors[i-1] for i in range(q))
    options=initial_sets(q,m,colors)
    counts={}
    for r in range(q):
        used=set()
        for i in range(1,m):
            if i%q!=r:continue
            left,right=options[i]
            assert left and right and all(i-q<=k<i for k in left)
            assert all(i<=k<i+q for k in right)
            assert used.isdisjoint(left|right)
            used.update(left|right)
            counts[i]=len(left)*len(right)
    triple=sum(counts[r]*counts[r+q]*counts[r+2*q] for r in range(1,s))
    weight=Fraction(4,(m-3)*(m-5)*(m-q-3))
    if s>=3:
        weight=min(weight,Fraction(4,(m-3)*(m-5)*(2*q-3)*(q-1)))
    if s==q:
        root=Fraction(2*(counts[q]+counts[2*q]),(m-1)*(m-q))
        root+=Fraction(16*counts[q]*counts[2*q],(m-3)*(2*q-2)*q)
    else:
        nt=counts[q]*counts[2*q]+counts[s]*counts[s+q]
        root=Fraction(4*nt,(m-3)*(2*q-2)*q)
    return weight*triple+root


def color(q,s):
    c=[r%2 for r in range(q)]
    if q%2:
        c[-1]=2
    return c


def finite_checks():
    rows=[]
    for q in range(4,44):
        for s in range(2,q+1):
            bound=probability(q,s,color(q,s))
            assert bound<1
            rows.append((q,s,bound))
    q,s,largest=max(rows,key=lambda x:x[2])
    return {'strict_bounds':len(rows),'largest':str(largest),'where':[q,s],
            'q4_m12':str(probability(4,4,color(4,4))),
            'q5_m15':str(probability(5,5,color(5,5)))}


if __name__=='__main__':print(json.dumps(finite_checks(),sort_keys=True))
