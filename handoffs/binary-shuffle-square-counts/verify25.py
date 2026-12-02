"""Reconcile disjoint forward shards against the independent folded enumeration."""
from pathlib import Path
import re
d=Path(__file__).parent
files=[(d/f'shuffle-square-even-25-{x}.log').read_text() for x in 'ACB']
start=0;total=0;members=None
for i,log in enumerate(files):
    m0=re.search(r'even word/queue memberships (\d+)',log)
    assert m0
    m=2*int(m0[1])
    if members is None:members=m
    assert members==m
    checkpoints=[(int(u),int(v)) for u,v in re.findall(r'^finished (\d+) partial (\d+)$',log,re.M)]
    end=[3735552,5308416,1<<24][i]
    wanted=list(range(start+65536,end,65536))+[end]
    assert [u for u,v in checkpoints if u<=end]==wanted
    vals=[v for u,v in checkpoints if u<=end]
    assert all(x<=y for x,y in zip(vals,vals[1:]))
    subtotal=2*vals[-1]
    if i:
        pat=r'^n 25 range (\d+) (\d+) square_words (\d+) half_queue_memberships (\d+)$'
        assert tuple(map(int,re.search(pat,log,re.M).groups()))==(start,end,subtotal,members)
    print(start,end,subtotal);total+=subtotal;start=end
fold=(d/'shuffle-folded-25.log').read_text()
assert tuple(map(int,re.search(r'^n 25 square_words (\d+) half_queue_memberships (\d+)$',fold,re.M).groups()))==(total,members)
print('half-length',25,'square_words',total,'memberships',members)
