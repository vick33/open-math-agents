from pathlib import Path
from sys import argv
from hashlib import sha256
import runpy
functions=runpy.run_path(str(Path(__file__).with_name('cluster-frontier.py')))
comp,canon=functions['comp'],functions['canon']
def make_frontier(root,primes):
    hosts={tuple(root)}
    for p in primes:
        updated=set()
        for v in hosts:
            if len({x%p for x in v})<p:
                updated.add(v)
                continue
            for r in range(p):
                for part in comp((x for x in v if x%p!=r),18):
                    if len(part)>=815:updated.add(canon(part))
        hosts=updated
        print(p,len(hosts),min(map(len,hosts)),max(map(len,hosts)),flush=True)
    return sorted(hosts,key=lambda h:(-len(h),h))
root=list(map(int,Path(argv[1]).read_text().splitlines()[11].split()))
res=make_frontier(root,map(int,argv[3:]))
with open(argv[2],'w') as f:
    for v in res:print(*v,file=f)
