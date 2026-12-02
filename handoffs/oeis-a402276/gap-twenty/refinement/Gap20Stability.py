from pathlib import Path
import math,sys,hashlib
H=list(map(int,Path(sys.argv[1]).read_text().split())); w=list(map(int,Path(sys.argv[2]).read_text().split()))
hset=set(H); ws=[]
for refl in [0,1]:
 z=[w[-1]-x for x in reversed(w)] if refl else w
 for x in H:
  if x+z[-1]>H[-1]:break
  if all(x+y in hset for y in z):ws.append((refl,x,[x+y for y in z]))
assert len(ws)==1,[(a,b) for a,b,_ in ws]
refl,trans,W=ws[0]; Wset=set(W)
print('canonical embedding',refl,trans)
pr=[p for p in range(2,len(W)+1) if p>=2 and all(p%d for d in range(2,math.isqrt(p)+1))]
stat=[]
for p in pr:
 counts=[0]*p
 for x in W:counts[x%p]+=1
 missing=[i for i in range(p) if not counts[i]]
 assert missing
 if len(missing)==1:stat.append((p,missing[0],min(z for z in counts if z)))
print('frozen class counts',stat)
for k in range(0,35):
 freezes=[(p,r) for p,r,c in stat if c>k]
 if not all(any(p==q for p,_ in freezes) for q in pr if q<=23):break
 host=[x for x in H if all(x%p!=r for p,r in freezes)]
 parts=[[]]
 for x in host:
  if parts[-1] and x-parts[-1][-1]>20:parts.append([])
  parts[-1].append(x)
 part=[h for h in parts if Wset<=set(h)]
 assert len(part)==1
 part=part[0]
 Path(f'frozen20-{k}.txt').write_text(' '.join(map(str,part))+'\n')
 print('radius',k,'frozen',len(freezes),'host',len(part),'extra',len(part)-len(W),'span',part[-1]-part[0])
