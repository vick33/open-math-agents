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
def neighbors(state):
 outside=whole^state
 indices=list(entries(state)); points=[H[i] for i in indices]
 allowed={j:state for j in entries(outside) if points[0]-20<=H[j]<=points[-1]+20}
 bounds={}
 for p,cls in classes.items():
  if len(cls)<p:continue
  lost=[r for r,v in cls.items() if not (v&state)]
  assert lost
  if len(lost)!=1:continue
  r=lost[0]; singles=0
  for v in cls.values():
   kept=v&state
   if kept and not (kept&(kept-1)):singles|=kept
  if p<=23:assert not singles
  for j in entries(cls[r]&outside):
   if j in allowed:
    allowed[j]&=singles
    if not allowed[j]:del allowed[j]
 for j,rem in allowed.items():
  x=H[j]
  if rem==state:
   return (state|(1<<j)),[]
 edges=[]
 for j,rem in allowed.items():
  x=H[j]
  for i in entries(rem):
   y=H[i]; loc=bisect_left(points,y)
   if loc and loc+1<len(points):
    left=points[loc-1];right=points[loc+1]
    if left<x<y:left=x
    if y<x<right:right=x
    if right-left>20:continue
   else:
    # Deleting an endpoint can isolate the new site immediately beyond it.
    if loc==0 and x<y and points[1]-x>20:continue
    if loc==len(points)-1 and x>y and x-points[-2]>20:continue
   edges.append(state^(1<<j)^(1<<i))
 return None,edges
cap=int(sys.argv[3]); q=deque([initial]); seen={initial:0}; hist=Counter();edgecount=0;processed=0
while q and len(seen)<=cap:
 s=q.popleft(); hit,edges=neighbors(s)
 if hit:
  Path('improved20.log').write_text(' '.join(str(H[i]) for i in entries(hit))+'\n');print('IMPROVED',len(list(entries(hit))),flush=True);break
 processed+=1;hist[len(edges)]+=1;edgecount+=len(edges)
 for t in edges:
  if t not in seen:seen[t]=seen[s]+1;q.append(t)
 if processed%1000==0:print('at',processed,len(seen),min(seen[s] for s in q) if q else -1,flush=True)
else:
 print('complete',not q,'processed',processed,'states',len(seen),'directedEdges',edgecount,'degrees',sorted(hist.items()),'BFS distance',sorted(Counter(seen.values()).items()),'exchange distances',sorted(Counter((s^initial).bit_count()//2 for s in seen).items()),flush=True)
 if not q:
  stable=set.intersection(*(set(entries(s)) for s in seen));unions=set.union(*(set(entries(s)) for s in seen))
  print('core',len(stable),'union',len(unions),'spans',sorted(Counter(H[s.bit_length()-1]-H[(s&-s).bit_length()-1] for s in seen).items()),flush=True)
  Path('exchange20-component.txt').write_text(''.join(f'{s:x}\n' for s in sorted(seen)))
