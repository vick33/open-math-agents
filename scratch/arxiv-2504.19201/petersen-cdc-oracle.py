import itertools, json, random, runpy, sys
from pathlib import Path
from collections import Counter
d=Path(__file__).parent
name=sys.argv[1]
covers=runpy.run_path(str(d/(name+".py")))["covers"]
random_source=random.Random(27482)
for m in range(5):
    for j in range(50):
        masks=[a for a in range(1<<m) if a==0 or random_source.randrange(4)==0]
        random_source.shuffle(masks)
        expected=[t for t in itertools.combinations_with_replacement(sorted(masks),5) if all(sum(x>>b&1 for x in t)==2 for b in range(m))]
        actual=sorted(covers(masks,m))
        if actual!=expected: raise AssertionError((m,masks,actual[:3],expected[:3]))
print("Passed 250 direct-oracle cases",flush=True)
edges=[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]
at=[sum(1<<j for j,e in enumerate(edges) if i in e) for i in range(10)]
evens=[x for x in range(1<<15) if all((a&x).bit_count()%2==0 for a in at)]
assert len(evens)==64
cov=sorted(covers(evens,15))
assert len(cov)==len(set(cov))
tally=Counter()
for t in cov:
    assert t==tuple(sorted(t)) and len(t)==5 and all(x in evens for x in t)
    assert all(sum(x>>j&1 for x in t)==2 for j in range(15))
    for x in t:
        visits=bool(x&at[0])
        defects=sum(not(x&a) for a in at[1:])
        tally[(visits,defects,x.bit_count())]+=1
out=dict(even_sets=len(evens),covers=cov,profiles=[dict(visits=v,defects=d,length=l,marked_members=count) for (v,d,l),count in sorted(tally.items())])
(d/(name+"-verified.json")).write_text(json.dumps(out,indent=2))
print(len(cov),"covers",sorted(tally.items()))
