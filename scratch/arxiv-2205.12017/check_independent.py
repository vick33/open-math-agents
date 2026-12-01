"""Independent backward reachability and Hall/matching checks for the threefold certificate."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import json
import sys


def backward_block(i,colors,m):
    q=len(colors)
    def undo(at,until):
        slots={at}
        for t in reversed(range(until)):
            old=slots.copy()
            for x in old:
                if x>0 and colors[x%q]==t:slots.add(x-1)
                if x<m-1 and colors[(x+1)%q]==t:slots.add(x+1)
        return slots
    return undo(i-1,colors[i%q]),undo(i,colors[i%q])


def check_rows():
    count=0;worst=Fraction()
    for q in range(4,44):
        for s in range(2,q+1):
            colors=[0 if x%2==0 else 1 for x in range(q)]
            if q%2:colors[-1]=2
            m=2*q+s
            ps={i:backward_block(i,colors,m) for i in range(1,m)}
            h=[0]+[len(ps[i][0])*len(ps[i][1]) for i in range(1,m)]
            share=Fraction()
            for r in range(q):
                idx=[i for i in range(m+1) if i%q==r]
                mov=[i for i in idx if 0<i<m]
                ends=[i for i in idx if i in (0,m)]
                windows=[ps[i][0]|ps[i][1] for i in mov]
                assert all(not a&b for a,b in combinations(windows,2))
                if not ends and len(mov)==3:
                    i,j,k=mov
                    b=Fraction(4*h[i]*h[j]*h[k],(m-3)*(m-5)*(m-q-3))
                    if s>=3:
                        b=min(b,Fraction(4*h[i]*h[j]*h[k],(m-3)*(m-5)*(2*q-3)*(q-1)))
                    share+=b
                elif len(ends)==1 and len(mov)==2:
                    i,j=mov;share+=Fraction(4*h[i]*h[j],(m-3)*(2*q-2)*q)
                elif len(ends)==2:
                    i,j=mov
                    share+=Fraction(2*(h[i]+h[j]),(m-1)*(m-q))
                    share+=Fraction(16*h[i]*h[j],(m-3)*(2*q-2)*q)
            assert share<1,(q,s,share)
            count+=1;worst=max(worst,share)
    return count,str(worst)


def hall_checks():
    from importlib.util import spec_from_file_location,module_from_spec
    p=Path(__file__).parent/'beauty-alspach-hall.py'
    spec=spec_from_file_location('hall',p);mod=module_from_spec(spec);spec.loader.exec_module(mod)
    vertices=range(5)
    options=list(combinations(vertices,2))
    verified=0
    for k in range(5):
        for es in combinations_with_replacement(options,k):
            for nr in range(3):
                for reserve in combinations(vertices,nr):
                    z=set(reserve)
                    answer=mod.hall_witness(es,z)
                    exists=any(len(set(a))==k and not set(a)&z for a in product(*es))
                    assert (answer is None)==exists
                    if answer is not None:
                        avail={v for i in answer for v in es[i]}-z
                        assert len(avail)<len(answer) and len(set(answer))==len(answer)
                    verified+=1
    return verified


if __name__=='__main__':
    print(json.dumps({'switch_rows':check_rows(),'hall_instances':hall_checks()}))
