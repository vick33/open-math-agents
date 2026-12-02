from __future__ import annotations
import sys,time,resource
n=int(sys.argv[1]);cap=int(sys.argv[2]);depth=int(sys.argv[3])
T=1<<n;whole=(1<<T)-1
ms=[]
for k in range(n):
 t=1<<k;z=((1<<t)-1)<<t
 for h in range(n-k-1):z|=z<<(2*t*(1<<h))
 ms.append((whole^z,z))
def extend(P,mask,b):
 k=len(P)
 return [((P[i-1]&mask[i-1][b]) if 0<i<=n else 0)|((P[i]&mask[k-1-i][b]) if i<k and k-1-i<n else 0) for i in range(k+1)]
def choices(P,mask):
 R=[]
 for row in P:
  for b in (0,1):R.append(extend(row,mask,b))
 return R
def union(row):
 z=0
 for v in row:z|=v
 return z
F=B={0:[whole]};active=[(0,0)]
for t in range(1,depth+1):
 start=time.monotonic();L={2*x+a for x,y in active for a in range(1 if t==1 else 2)};R={2*y+b for x,y in active for b in range(2)}
 F={i:extend(F[i//2],ms,i%2) for i in L};B={j:extend(B[j//2],ms[::-1],j%2) for j in R}
 u={i:union(v) for i,v in F.items()};v={i:union(z) for i,z in B.items()}
 new=[]
 for x,y in active:
  for a in range(1 if t==1 else 2):
   for b in range(2):
    i,j=2*x+a,2*y+b
    if (u[i]&v[j]).bit_count()>cap:new.append((i,j))
 print(t,len(active)*4 if t>1 else 2,len(new),round(time.monotonic()-start,2),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
 active=new
if depth==n:
 scores={}
 for i,j in active:
  z=0
  for k in range(n+1):z|=F[i][k]&B[j][n-k]
  score=z.bit_count()
  if score>cap:
   w=format(i,'0'+str(n)+'b')+format(j,'0'+str(n)+'b')[::-1]
   scores.setdefault(score,[]).append(w)
 if scores:
  best=max(scores);print('MAX',n,best,sorted(scores[best]),'HIST',sorted((k,len(v)) for k,v in scores.items()))
 else:print('CAP',n,cap)
