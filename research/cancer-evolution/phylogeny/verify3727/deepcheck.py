"""Check the supplementary upper bounds using the cut enumeration in deep.py."""
from deep import test
for m,limits in [(3,(4,2,1)),(4,(4,3,1)),(5,(3,3,2))]:
    for b,limit in enumerate(limits):
        assert not test(m,b,limit+1)
        if limit>1:assert test(m,b,limit)
