from pathlib import Path
import runpy,json
from collections import Counter
d=Path(__file__).parent
gs=json.loads((d/'quartic-base-data.json').read_text())
def run(name,g):
    nums=iter(map(int,(d/('quartic-double-'+name+'.txt')).read_text().split()));n,m,k,count=(next(nums) for _ in range(4))
    edges=[tuple(next(nums) for _ in range(3)) for i in range(m)]
    ps=runpy.run_path(str(d/'quartic-base.py'))['cycles'](n,[(u,v) for u,v,c in edges],5)
    adj=[[] for i in range(n)]
    for i,(u,v,c) in enumerate(edges):adj[u].append((v,i));adj[v].append((u,i))
    pats=Counter();strong=[];paired=[]
    for a in range(count):
        S,r=next(nums),next(nums)
        for _ in range(2*r):next(nums)
        remain={i for i in range(n) if not(S>>i&1)};obs=[]
        while remain:
            root=min(remain);colors={root:0};stack=[root];es=set();bip=True;remain.remove(root)
            while stack:
                v=stack.pop()
                for w,i in adj[v]:
                    if S>>w&1:continue
                    es.add(i)
                    if w not in colors:colors[w]=1-colors[v];remain.remove(w);stack.append(w)
                    elif colors[v]==colors[w]:bip=False
            if not bip:
                mc=sum(1<<i for i in es);pent=[p for p in ps if p&mc==p]
                obs.append((len(es)-len(colors)+1,pent))
        pats[tuple(sorted((b,len(c)) for b,c in obs))]+=1
        if all(r==1 and len(c)==1 for r,c in obs):strong.append((S,[c[0] for _,c in obs]))
        if len(obs)==1 and obs[0][0]==2 and len(obs[0][1])==2:
            paired.append([S,*obs[0][1]])
    print(name,'direct suitable independent sets',len(strong),'patterns',pats.most_common(8),'pentagon pairs',len(paired),flush=True)
    (d/('quartic-four-'+name+'.json')).write_text(json.dumps(dict(direct=strong,pairs=paired)))
for nm,g in [('brinkmann',gs['brinkmann']),('dodeca',gs['dodeca'][0]['representative'])]:run(nm,g)
