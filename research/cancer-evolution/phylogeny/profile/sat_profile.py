"""Audit the indispensable 19 cases per solver from large.log."""
from pathlib import Path
from collections import Counter
import sys
def verify(path):
    required={(k,n,s) for k in (6,7) for n in range(11,3*k+1) for s in ('cadical195','kissat404')}
    got=Counter()
    for line in Path(path).read_text().splitlines():
        fields=line.split()
        if len(fields)!=6:continue
        k,h,n,s,status,t=fields
        key=(int(k),int(n),s)
        if h=='1' and key in required:
            assert status=='False'
            got[key]+=1
    assert got==Counter(required)
    print('All 19 necessary cases negative with both solvers')
if __name__=='__main__':verify(sys.argv[1] if len(sys.argv)>1 else 'large.log')
