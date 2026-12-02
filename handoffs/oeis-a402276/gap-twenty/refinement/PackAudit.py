"""Cross-check v10 against brute admissible subsets and positive witness supersets."""
from pathlib import Path
from itertools import combinations
from random import Random
import sys,subprocess,re,tempfile,time
def primes(n):return [p for p in range(2,n+1) if all(p%d for d in range(2,int(p**.5)+1))]
def admissible(h,g):
 return all(b-a<=g for a,b in zip(h,h[1:])) and all(len({x%p for x in h})<p for p in primes(len(h)))
def maximum(h,g):
 for k in range(len(h),0,-1):
  if any(admissible(s,g) for s in combinations(h,k)):return k
 return 0
def run(exe,h,g,lb,temp,timeout=60):
 (temp/'host.txt').write_text(' '.join(map(str,h))+'\n')
 raw=subprocess.run([exe,str(g),'0','0',str(lb),'12',str(temp/'host.txt')],capture_output=True,timeout=timeout,check=True)
 out=raw.stdout.decode();msg=raw.stderr.decode()
 m=re.search(r'^done best (\d+) visits (\d+) pruned (\d+) dual (\d+) packed (\d+) budget_options (\d+) used (\d+)$',msg,re.M)
 assert m,msg
 results=list(map(int,m.groups()))
 for v in re.finditer(r'^NEW (\d+) span \d+ at \d+\n([0-9 ]+)$',out,re.M):
  n=int(v.group(1));a=list(map(int,v.group(2).split()))
  assert n==len(a) and len(set(a))==n and admissible(a,g),(h,g,lb,v.group())
 return results
def main():
 exe=sys.argv[1]; witness=sorted(map(int,Path(sys.argv[2]).read_text().split()));big=sorted(map(int,Path(sys.argv[3]).read_text().split()))
 assert len(witness)==1017 and admissible(witness,20) and witness[-1]==8840
 bigset=set(big); placements=[]
 for refl in [0,1]:
  w=[witness[-1]-p for p in reversed(witness)] if refl else witness
  for x in big:
   if x+w[-1]>big[-1]:break
   if all(x+y in bigset for y in w):placements.append([x+y for y in w])
 assert placements
 rng=Random(344732)
 with tempfile.TemporaryDirectory() as d:
  temp=Path(d);nodes=0;ec=0;cases=0
  for g in (4,6,8):
   for j in range(50):
    length=rng.randrange(9,16);host=[rng.randrange(0,8)]
    for _ in range(length-1):host.append(host[-1]+rng.choice(list(range(2,g+1,2))))
    opt=maximum(host,g);lb=max(0,opt-(j%2))
    ans=run(exe,host,g,lb,temp);assert ans[0]==opt,(j,host,g,opt,ans)
    nodes+=ans[1];ec+=ans[-2];cases+=1
  print('brute',cases,'calls',nodes,'nodes',ec,'option exclusions',flush=True)
  for n in (0,1,3,7,12,17,25,32,40):
   w=rng.choice(placements);outside=sorted(i for i in bigset-set(w) if w[0]<i<w[-1])
   h=sorted(w+rng.sample(outside,n));ans=run(exe,h,20,1016,temp,180)
   assert ans[0]>=1017
   print('positive',n,'extras',ans,flush=True)
if __name__=='__main__':main()
