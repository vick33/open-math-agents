from math import gcd,isqrt
from collections import Counter
import json
from pathlib import Path
from sys import argv
def primes(u):
 return [p for p in range(2,u+1) if all(p%d for d in range(2,isqrt(p)+1))]
def canon(v):
 w=tuple(x-v[0] for x in v)
 return min(w,tuple(w[-1]-x for x in reversed(w)))
def comp(v,d):
 old=[]
 for x in v:
  if old and x-old[-1]>d:
   yield old;old=[]
  old.append(x)
 if old: yield old
def wheel(d):
 m=1
 for p in primes(37):
  m*=p
  vals=[x for x in range(m) if gcd(m,x)==1]
  cut=next((x for x,y in zip(vals,vals[1:]) if y-x>d),None)
  if cut is not None:break
 vs=[x for x in vals if x>cut]+[x+m for x in vals if x<=cut]
 return {canon(v) for v in comp(vs,d)},p
def main():
 d,goal,stop=map(int,argv[1:])
 nodes,last=wheel(d)
 for p in primes(stop):
  if p<=last:continue
  out=set()
  for v in nodes:
   if len(set(x%p for x in v))<p:
    out.add(v);continue
   for r in range(p):
    for w in comp((x for x in v if x%p!=r),d):
     if len(w)>=goal:out.add(canon(w))
  nodes=out
  print(p,len(nodes),max(map(len,nodes)),sorted(Counter(len(v)//50 for v in nodes).items()),flush=True)
 with open('frontier-'+str(d)+'-'+str(stop)+'.txt','w') as f:
  for v in sorted(nodes,key=lambda v:(-len(v),v)):
   print(*v,file=f)
if __name__=='__main__':main()
