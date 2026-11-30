"""Independently verify the residual-transposition count for A345453."""
from itertools import permutations
from math import comb
from pathlib import Path
from time import monotonic
import importlib.util, json
d=Path(__file__).parent
def read(name):
    spec=importlib.util.spec_from_file_location(name,d/(name+".py"))
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    return mod
counter=read("beauty-pair-count").count_pairs
step=read("gaston-forward-original").optimist_step
start=monotonic(); exact={}
for m in range(1,81):
    got=counter(m)
    expected=(m-1)*comb(max(m-2,0),2)+(m//2-1 if m%2==0 else 0)
    assert got==expected,(m,got,expected)
    if m<=9:
        total=0
        for p in permutations(range(m)):
            if all(i!=v for i,v in enumerate(p)):
                s=step(p)
                if sum(i!=v for i,v in enumerate(s))==2: total+=1
        assert got==total,(m,got,total)
        exact[m]=total
print(json.dumps({"formula_verified_m":[1,80],"full_permutation_check_m":[1,9],"direct_counts":exact,"seconds":round(monotonic()-start,2)}))
