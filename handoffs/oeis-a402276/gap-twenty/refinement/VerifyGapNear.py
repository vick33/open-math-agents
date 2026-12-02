from pathlib import Path
import collections,gzip,sys,math,itertools
root=Path(__file__).resolve().parent
host=list(map(int,Path(sys.argv[1]).read_text().split())); witness=list(map(int,Path(sys.argv[2]).read_text().split()))
idx={x:i for i,x in enumerate(host)};W=sum(1<<idx[x] for x in witness);nb=len(host)
primes=[p for p in range(2,1018) if all(p%d for d in range(2,math.isqrt(p)+1))]
blocks={}
for p in primes:
 b=[0]*p
 for i,x in enumerate(host):b[x%p]|=1<<i
 blocks[p]=b
def masks(file):
 s=Path(file).read_bytes()
 if file.endswith('.gz'):s=gzip.decompress(s)
 return {int(i,16) for i in s.splitlines()}
def goodcheck(v):
 assert v.bit_count()==1017 and 0<v<1<<nb
 es=[x for i,x in enumerate(host) if (v>>i)&1]
 assert max(b-a for a,b in zip(es,es[1:]))<=20
 for p,cls in blocks.items():
  if p<=23:
   counts=[(v & m).bit_count() for m in cls]
   assert counts.count(0)==1 and min(c for c in counts if c)>2
  elif all(m for m in cls):assert any(not(v&m) for m in cls)
def graph(vs,k,num,edges):
 assert W in vs and len(vs)==num
 ls=list(vs);nei={v:[] for v in ls};counts=0
 for i,u in enumerate(ls):
  for v in ls[:i]:
   d=(u^v).bit_count()
   if d<=2*k:nei[u].append(v);nei[v].append(u);counts+=1
 assert counts==edges
 dist={W:0};q=collections.deque([W])
 while q:
  v=q.popleft()
  for w in nei[v]:
   if w not in dist:dist[w]=dist[v]+1;q.append(w)
 assert len(dist)==len(ls)
 print('graph',k,num,edges,'distance',sorted(collections.Counter(dist.values()).items()))
allvs=set()
for k,n,e,name in [(1,92,416,'exchange20-component.txt'),(2,1707,33069,'exchange20-two-component.txt')]:
 vs=masks(str(root/name) if (root/name).exists() else str(root/(name+'.gz')));graph(vs,k,n,e);allvs|=vs
for f in sys.argv[3:]:
 vs=masks(f);r=int(Path(f).name.split('-')[2].split('.')[0])
 assert max((W^v).bit_count() for v in vs)<=2*r
 assert {v for v in allvs if (W^v).bit_count()<=2*r}<=vs
 print('radius',r,'card',len(vs),'minimum common points',min((W&v).bit_count() for v in vs));allvs|=vs
for v in allvs:goodcheck(v)
print('direct cardinality, gap, all-prime and wheel-stability checks:',len(allvs))
