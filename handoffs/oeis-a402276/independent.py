"""Enumerate the six gap-ten extremizers by complete wheel components.
This is independent of the anchored finite-range tree used in Lean.
"""
from fractions import Fraction
from math import gcd,isqrt
from itertools import groupby

def primes(limit):
    return [p for p in range(2,limit+1) if all(p%d for d in range(2,isqrt(p)+1))]

def canon(h):
    x=tuple(t-h[0] for t in h)
    return min(x,tuple(x[-1]-t for t in x[::-1]))

def parts(h, step):
    group=[]
    for x in h:
        if group and x-group[-1]>step:
            yield group
            group=[]
        group.append(x)
    if group: yield group

def extremizers(step,threshold):
    modulus=1
    for p in primes(37):
        modulus*=p
        wheel=[x for x in range(modulus) if gcd(x,modulus)==1]
        cut=next((x for x,y in zip(wheel,wheel[1:]) if y-x>step),None)
        if cut is not None: break
    cycle=[x for x in wheel if cut<x]+[modulus+x for x in wheel if x<=cut]
    nodes={canon(h) for h in parts(cycle,step) if len(h)>=threshold}
    for q in primes(max(map(len,nodes))):
        newer=set()
        for h in nodes:
            if len(set(x%q for x in h))<q: newer.add(h);continue
            for r in range(q):
                for v in parts([x for x in h if x%q!=r],step):
                    if len(v)>=threshold:newer.add(canon(v))
        nodes=newer
    return sorted(nodes)

def main():
    reps=extremizers(10,75)
    assert len(reps)==3 and all(len(h)==75 and h[-1]==450 for h in reps)
    assert all(len(set(x%p for x in h))<p for h in reps for p in primes(75))
    union=sorted(set().union(*reps))
    assert len(union)==76
    omitted={next(iter(set(union)-set(h))): h for h in reps}
    assert set(omitted)=={212,240,426}
    print('common 76 offsets:',','.join(map(str,union)))
    for a,h in sorted(omitted.items()):
        rat=Fraction(1)
        for p in primes(450):
            rat*=Fraction(p-len({x%p for x in h}),p-len({x%p for x in omitted[426]}))
        print('omitted',a,'relative to omission 426:',rat)

if __name__=='__main__': main()
