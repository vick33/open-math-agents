from ctypes import CDLL, c_int, c_uint64, POINTER
from collections import defaultdict
from itertools import permutations
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import sys
d=Path(__file__).parent
sp=spec_from_file_location("pivot",d/"beauty-optimist-pivots.py")
piv=module_from_spec(sp);sp.loader.exec_module(piv)
fn=CDLL(sys.argv[1]).extension_mask
fn.argtypes=[POINTER(c_int),c_int];fn.restype=c_uint64
checked=0;edges=0
for m in range(2,9):
    mask=defaultdict(int)
    for p in permutations(range(m+1)):
        if any(i==v for i,v in enumerate(p)):continue
        parent=piv.removable_pivots(p)
        if parent:
            a,q=parent
            assert not mask[q]>>a&1
            mask[q]|=1<<a
            edges+=1
    for q in permutations(range(m)):
        if all(i!=v for i,v in enumerate(q)):
            assert fn((c_int*m)(*q),m)==mask[q],(m,q)
            checked+=1
print("Matched all masks for",checked,"derangements;",edges,"single-pivot edges.")
