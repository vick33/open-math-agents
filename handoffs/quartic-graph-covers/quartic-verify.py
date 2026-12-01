from pathlib import Path
import runpy,itertools,random,math
d=Path(__file__).parent
base=runpy.run_path(str(d/"quartic-base.py"))
oracle=base["oracle_col"]
from json import loads
g=loads((d/"quartic-base-data.json").read_text())
color=runpy.run_path(str(d/"beauty-quartic-color-retry.py"))["coloring"]
cycles=base["cycles"]
def ck(n,e,k):
    cert=color(n,e,k)
    if cert is not None:assert len(cert)==n and all(0<=c<k for c in cert) and all(cert[u]!=cert[v] for u,v in e)
    assert (cert is None)==(oracle(n,e,k) is None)
def independently_cycles(n,e,k):
    edgeids={tuple(x):i for i,x in enumerate(e)}
    opts=set()
    for seq in itertools.combinations(range(n),k):
        for p in itertools.permutations(seq[1:]):
            if p[0]>=p[-1]:continue
            a=(seq[0],)+p
            es=[tuple(sorted((a[i-1],a[i]))) for i in range(k)]
            if all(x in edgeids for x in es):opts.add(sum(1<<edgeids[x] for x in es))
    return sorted(opts)
for n in range(1,6):
    all_e=list(itertools.combinations(range(n),2))
    for mask in range(1<<len(all_e)):
        e=[edge for i,edge in enumerate(all_e) if mask>>i&1]
        for k in range(1,4):ck(n,e,k)
        for k in range(3,n+1):assert cycles(n,e,k)==independently_cycles(n,e,k)
print('exhaustive coloring and cycle tests passed on all 1099 simple labeled graphs (orders 1 through 5)',flush=True)
for data in [g['brinkmann'],g['dodeca'][0]['representative']]:
    e=data['edges'];n=data['n'];ck(n,e,3);ck(n,e,4)
    failures=[i for i in range(len(e)) if color(n,e[:i]+e[i+1:],3) is None]
    for i in range(len(e)):ck(n,e[:i]+e[i+1:],3)
    print(n,'edges whose deletion preserves 4-color requirement',failures,flush=True)
