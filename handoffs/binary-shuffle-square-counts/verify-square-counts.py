from pathlib import Path
import re
d=Path(__file__).parent
def read(name):
    counts={}
    for line in (d/name).read_text().splitlines():
        n,c,m=map(int,re.fullmatch(r"n (\d+) square_words (\d+) half_queue_memberships (\d+)",line).groups())
        counts[n]=(c,m)
    return counts
f=read("shuffle-square-midpoint.log")
f.update(read("shuffle-square-midpoint-23.log"))
f.update(read("shuffle-square-midpoint-24.log"))
r=read("shuffle-inverse-counts.log")
r.update(read("shuffle-folded-24.log"))
for n in r:assert r[n]==f[n]
expected=[(439561303878,115242740),(1786233869106,292284456),(7251557325452,742381310),(29411072087954,1883270212),(119176997705278,4781907558)]
assert [f[n] for n in range(20,25)]==expected
assert [f[n][0] for n in range(1,20)]==[2,6,22,82,320,1268,5102,20632,83972,342468,1399296,5720966,23396618,95654386,390868900,1596000418,6511211718,26538617050,108060466284]
pattern=r"n 20 prefix_bits 12 shards \[(\d+),(\d+)\) of 2048 best (\d+) first_word (\d+) ties_zero (\d+) positive_zero (\d+) incidences_zero (\d+)"
shards=[tuple(map(int,re.fullmatch(pattern,(d/name).read_text().splitlines()[-1]).groups())) for name in ("shuffle-twenty-30.log","shuffle-twenty-31.log")]
assert [s[:2] for s in shards]==[(0,1024),(1024,2048)]
assert 2*sum(s[-2] for s in shards)==f[20][0]
assert sum(s[-1] for s in shards)==3885808319414
assert max((s[2],s[3]) for s in shards)==(1428,183251937963)
print("All five new counts and queue memberships match; direct n=20 root census and all 19 earlier nonempty counts agree.")

