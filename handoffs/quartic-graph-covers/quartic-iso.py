from pathlib import Path
import json
d=Path(__file__).parent
og=json.loads((d/'quartic-base-data.json').read_text())['dodeca'][0]['representative']
a=[set() for _ in range(og['n'])]
for u,v in og['edges']:a[u].add(v);a[v].add(u)
obj=json.loads((d/'quartic-house-1138.json').read_text(encoding='utf-8-sig'))
b=[set(s) for s in obj['adjacencyList']]
assert len(a)==len(b) and all(j in b[i] and i in b[j] for i,r in enumerate(b) for j in r)
def search(m,unused):
    if not unused:return m.copy()
    i=max((i for i in range(len(a)) if i not in m),key=lambda i:(len(a[i]&m.keys()),-i))
    for j in sorted(unused):
        if all((t in a[i])==(v in b[j]) for t,v in m.items()):
            m[i]=j;ans=search(m,unused-{j})
            if ans is not None:return ans
            del m[i]
r=search({},set(range(len(b))))
if r is None:print('not isomorphic')
else:
    p=[r[i] for i in range(len(a))]
    assert set(p)==set(range(len(a))) and all({p[j] for j in a[i]}==b[p[i]] for i in range(len(a)))
    print('isomorphism',p)
    (d/'quartic-1138-iso.json').write_text(json.dumps(p))
