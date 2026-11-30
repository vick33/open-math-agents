"""Cross-check generated functions and compare the entire search to ordinary enumeration."""
import importlib.util,itertools,math,random,json
from collections import defaultdict
from pathlib import Path
d=Path(__file__).parent
spec=importlib.util.spec_from_file_location("scan",d/"lucas-span.py")
scan=importlib.util.module_from_spec(spec);spec.loader.exec_module(scan)
for exps in itertools.product(range(4),repeat=3):
    factors=tuple((p,e) for p,e in zip((2,3,5),exps) if e)
    value=math.prod(p**e for p,e in factors)
    for count in [-1,0,1,2,7,23,160]:
        got=sorted(scan.divisors(factors,count))
        expected=[x for x in range(1,count+1) if value%x==0]
        assert got==expected
for n in range(9):
    for roots in itertools.combinations(range(12),n):
        for span in (0,1,3,5,7,11):
            assert scan.four(roots,span)==any(max(q)-min(q)<=span for q in itertools.combinations(roots,4))
cap=200000; luc=[2,1]
while luc[-1]+luc[-2]<=cap:luc.append(luc[-1]+luc[-2])
groups=defaultdict(list)
for l in luc:
    for root in range(math.isqrt(cap-l)+1):
        groups[l+root*root].append(root)
checks=[]
for span in (3,10,30,100):
    for m in (3,4):
        expected={t for t,roots in groups.items() if any(max(q)-min(q)<=span for q in itertools.combinations(roots,m))}
        found=set(scan.search(span,cap,multiplicity=m)["witnesses"])
        assert found==expected,(span,m,found^expected)
        if m==3: assert 11 in found
        checks.append((span,m,len(expected)))
print(json.dumps({"cap":cap,"checks":checks,"bounded_divisor_fixtures":448,"close_four_fixtures":sum(math.comb(12,n) for n in range(9))*6}))
