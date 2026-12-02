"""Audit canonical decompositions and emit linear sorted-list certificates for Lean."""
from pathlib import Path
from math import gcd
from collections import Counter
import json
d=Path(__file__).parent
def split(u):
    v=u; s=1;p=2
    while p*p<=v:
        power=0
        while v%p==0:power+=1;v//=p
        if power==1:s*=p
        p=3 if p==2 else p+2
    if v!=1:s*=v
    return s,u//s
def write(n,only_primitive=False,expected=None):
    cert=[];first=-1;observed=Counter();weights=Counter();sample=[]
    for line in (d/f'lifts-{n}.txt').read_text().splitlines():
        a,b,c,f,g,s,U,t,V=map(int,line.split());x=a*a*b**3;y=c*c*f**3
        assert x+y==n and first<x and g==gcd(x,y);first=x
        if x and y:
            assert split(x//g)==(s,U) and split(y//g)==(t,V) and gcd(s,t)==1 and g%s==0 and g%t==0
            assert split(U)[0]==split(V)[0]==1
            weights[s,t]+=1
        observed[g]+=1
        if not only_primitive or (x and y and g==1):cert.append((a,b,c,f))
    assert expected is not None and len(cert)==expected
    ns='PrimitiveAt' if only_primitive else 'SortedAt'
    header=['import PowerfulSortedWitness','namespace OMA.SquarefulSum',f'namespace {ns}{n}','open AdditiveCombinatorics','set_option maxHeartbeats 0','set_option maxRecDepth 200000', 'def rows : List RepWitness := ['+',\n'.join('⟨%s,%s,%s,%s⟩'%r for r in cert)+']']
    if only_primitive:
        header.extend([f'theorem lower : {len(cert)} ≤ (primitivePairs 1 {n}).card :=', f'  cert_primitive_lower {n} rows (by decide +kernel) (by decide +kernel)'])
    else:
        header.extend([f'theorem lower : {len(cert)} ≤ sumRep {{v : ℕ | Nat.Powerful v}} {n} :=', f'  cert_lower {n} rows (by decide +kernel) (distinct_first_of_increasing rows (by decide +kernel))'])
    header.extend(['#print axioms lower',f'end {ns}{n}','end OMA.SquarefulSum'])
    (d/f'{ns}{n}.lean').write_text('\n'.join(header)+'\n',encoding='utf-8')
    return dict(n=n,orderedsum=sum(observed.values()),positive_coprime=observed[1],gcd_histogram=dict(sorted(observed.items())),observed_weight_pairs=len(weights))
if __name__=='__main__':
    results=[write(74284052601,True,256),write(551472893571600,False,2647)]
    (d/'literal-counts.json').write_text(json.dumps(results,indent=2))
