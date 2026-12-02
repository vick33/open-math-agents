from bisect import bisect_left
from collections import Counter,deque
from math import isqrt
from pathlib import Path
import sys,time,json
H=list(map(int,Path(sys.argv[1]).read_text().split()));W=set(map(int,Path(sys.argv[2]).read_text().split()))
Hset=set(H);assert W<=Hset and len(W)==1017
pr=[p for p in range(2,1019) if all(p%d for d in range(2,isqrt(p)+1))]
classes={p:{} for p in pr}
for p in pr:
 for i,x in enumerate(H):classes[p][x%p]=classes[p].get(x%p,0)|(1<<i)
index={x:i for i,x in enumerate(H)};initial=sum(1<<index[x] for x in W); whole=(1<<len(H))-1
def entries(mask):
 while mask:
  bit=mask&-mask;yield (bit.bit_length()-1);mask-=bit
from itertools import combinations
def connected(s):
 ix=entries(s)
 try:prev=next(ix)
 except StopIteration:return True
 for i in ix:
  if H[i]-H[prev]>20:return False
  prev=i
 return True
def neighbors(state):
 outside=whole^state
 indices=list(entries(state));pts=[H[i] for i in indices]
 candidates=set(i for i in entries(outside) if pts[0]-40<=H[i]<=pts[-1]+40)
 info=[]
 for p,cls in classes.items():
  if len(cls)<p:continue
  missing=[r for r,v in cls.items() if not (v&state)]
  assert missing
  if len(missing)>2:continue
  variants=[(r,v&state) for r,v in cls.items() if 1<=(v&state).bit_count()<=2]
  if p<=23:assert len(missing)==1 and not variants
  if len(missing)==1 and not variants:
   candidates.difference_update(entries(cls[missing[0]]&outside))
  else:info.append((p,set(missing),variants))
 candidates=sorted(candidates);edges=set()
 def final(add,rem,target):
  nextstate=(state^rem)|add
  if target>1017:
   if not connected(nextstate):return None
   if target==1019 and len({H[i]%1019 for i in entries(nextstate)})==1019:return None
   return nextstate
  if connected(nextstate):edges.add(nextstate)
  return None
 for k in (1,2):
  for additions in combinations(candidates,k):
   add=sum(1<<j for j in additions);blocks=[]
   for p,missing,var in info:
    rs={H[j]%p for j in additions}
    if not missing<=rs:continue
    choices=[v for r,v in var if r not in rs and v.bit_count()<=k]
    if not choices:break
    blocks.append(choices)
   else:
    masks={0}
    for options in sorted(blocks,key=len):
     nxt=set()
     for u in masks:
      if any(u&v==v for v in options):nxt.add(u);continue
      for v in options:
       w=u|v
       if w.bit_count()<=k:nxt.add(w)
     masks=nxt
     if not masks:break
    for u in masks:
     left=k-u.bit_count()
     for pad in range(left+1):
      for extra in combinations(entries(state^u),pad):
       rem=u|sum(1<<i for i in extra)
       hit=final(add,rem,1017+k-rem.bit_count())
       if hit:return hit,[]
 return None,edges
cap=int(sys.argv[3]); q=deque([initial]); seen={initial:0}; hist=Counter();edgecount=0;processed=0
while q and len(seen)<=cap:
 s=q.popleft(); hit,edges=neighbors(s)
 if hit:
  Path('improved20.log').write_text(' '.join(str(H[i]) for i in entries(hit))+'\n');print('IMPROVED',len(list(entries(hit))),flush=True);break
 processed+=1;hist[len(edges)]+=1;edgecount+=len(edges)
 for t in edges:
  if t not in seen:seen[t]=seen[s]+1;q.append(t)
 if processed%100==0:print('at',processed,len(seen),min(seen[s] for s in q) if q else -1,flush=True)
else:
 print('complete',not q,'processed',processed,'states',len(seen),'directedEdges',edgecount,'degrees',sorted(hist.items()),'BFS distance',sorted(Counter(seen.values()).items()),'exchange distances',sorted(Counter((s^initial).bit_count()//2 for s in seen).items()),flush=True)
 if not q:
  stable=set.intersection(*(set(entries(s)) for s in seen));unions=set.union(*(set(entries(s)) for s in seen))
  print('core',len(stable),'union',len(unions),'spans',sorted(Counter(H[s.bit_length()-1]-H[(s&-s).bit_length()-1] for s in seen).items()),flush=True)
  Path('exchange20-two-component.txt').write_text(''.join(f'{s:x}\n' for s in sorted(seen)))
