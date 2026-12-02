"""Verify the finite A399821(9) equality family from its compact description."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import isqrt, prod
from pathlib import Path
import gzip
import json
import sys

here = Path(__file__).resolve().parent
def prime_list(n):
    return [p for p in range(2,n+1)
            if all(p%d != 0 for d in range(2,isqrt(p)+1))]

def main():
    assert len(prime_list(887)) == 154 and prime_list(907)[-2:] == [887,907]
    family = json.loads((here/'family.json').read_text())
    union, optional = set(family['union']), set(family['optional'])
    core = union - optional
    assert (len(core),len(optional),len(union)) == (796,29,825)
    constraints = {}
    for p in prime_list(815):
        if len({x % p for x in union}) < p:
            continue
        residues = sorted(set(range(p)) - {x % p for x in core})
        constraints[p] = [frozenset(x for x in optional if x % p == r) for r in residues]
    assert list(constraints) == [127,173,179,191,197,199,211,223,227]
    assert all(all(choices) for choices in constraints.values())
    costs = Counter()
    closures = set()
    for groups in product(*constraints.values()):
        deleted = frozenset.union(*groups)
        costs[len(deleted)] += 1
        if len(deleted) == 10:
            closures.add(deleted)
    assert costs == {10:336,11:1824,12:2400,13:1056,14:144}
    assert len(closures)==264
    accepted = []
    for dropped in closures:
        h = tuple(sorted(union - dropped))
        if max(y-x for x,y in zip(h,h[1:])) > 18:
            continue
        assert h[0]==0 and h[-1]==6908 and len(h)==815
        assert h < tuple(h[-1]-x for x in reversed(h))
        accepted.append(h)
    accepted.sort()
    archive = here/'opt18-all-unique.txt.gz'
    with gzip.open(archive,'rt') as stream:
        readback = [tuple(map(int, row.split()[1:])) for row in stream]
    assert len(set(readback)) == len(readback) == len(accepted) == 256
    assert accepted == sorted(readback)
    gaps = [(x,y) for x,y in zip(sorted(core),sorted(core)[1:]) if y-x>18]
    assert gaps == [(4356,4376)]
    print('796 common + 29 optional = 825 total positions')
    print('9 obstructing primes,',prod(map(len,constraints.values())),'choices')
    for p,groups in constraints.items():
        print('p',p,'omit one of',*[','.join(map(str,sorted(g))) for g in groups])
    print('costs',sorted(costs.items()),'minimum closures',len(closures))
    print('256 canonical shapes, 512 oriented shapes, span 6908 for all')
    # For p > 6908 every candidate occupies 815 distinct residues, giving
    # identical local Hardy–Littlewood factors for all shapes.
    ratios = [Fraction(1) for _ in accepted]
    chosen = [set(h)-core for h in accepted]
    varying = []
    for p in prime_list(6908):
        residues = {x%p for x in core}
        free = [p-len(residues | {x%p for x in v}) for v in chosen]
        assert min(free)>0
        if min(free)==max(free):
            continue
        varying.append(p)
        ratios = [old*Fraction(f,free[0]) for old,f in zip(ratios,free)]
    total = sum(ratios)
    best,worst = max(ratios),min(ratios)
    print('varying local factors',len(varying),'primes; distinct singular-series values',len(set(ratios)))
    for title,value in [('maximum',best),('minimum',worst)]:
        for i,r in enumerate(ratios):
            if r==value:
                print(title,'sorted shape',i+1,'omitted',sorted(union-set(accepted[i])))
                print('normalized mass among reflection classes',format(float(r/total),'.12g'))
    print('ratio max/min',format(float(best/worst),'.12g'))
    if len(sys.argv)>1:
        with open(sys.argv[1],'w') as f:
            print('class\tdeleted_offsets\trelative_numerator\trelative_denominator',file=f)
            for i,(h,r) in enumerate(zip(accepted,ratios),1):
                print(i,','.join(map(str,sorted(union-set(h)))),r.numerator,r.denominator,sep='\t',file=f)
if __name__=='__main__':
    main()
