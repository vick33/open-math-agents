"""Identify the translation/reflection orbits of the near-witness census."""
from pathlib import Path
import math,collections,sys,gzip,hashlib
H=list(map(int,Path(sys.argv[1]).read_text().split())); assert H==sorted(set(H))
w=set(map(int,Path(sys.argv[2]).read_text().split()))
def positions(v):
 while v:
  i=v&-v;yield H[i.bit_length()-1];v-=i
for fn in sys.argv[3:]:
 data=gzip.decompress(Path(fn).read_bytes())
 masks=[int(t,16) for t in data.splitlines()]
 direct=set();orbits=set();span=collections.Counter();reflect_symmetric=0
 full=(1<<len(H))-1;common=full;union=0
 for m in masks:
  common&=m;union|=m
  sites=list(positions(m));d=sites[-1]-sites[0];span[d]+=1
  gaps=bytes(y-x for x,y in zip(sites,sites[1:]));assert len(gaps)==1016 and max(gaps)<=20
  direct.add(gaps);orbits.add(min(gaps,gaps[::-1]));reflect_symmetric+=int(gaps==gaps[::-1])
 print(Path(fn).name,len(masks),'translated',len(direct),'isometry',len(orbits),'symmetric',reflect_symmetric,'span',sorted(span.items()),'core',common.bit_count(),'union',union.bit_count(),flush=True)
