from pathlib import Path
import collections,sys,gzip,hashlib
H=list(map(int,Path(sys.argv[1]).read_text().split()));ind={x:i for i,x in enumerate(H)}
W=list(map(int,Path(sys.argv[2]).read_text().split()));base=sum(1<<ind[x] for x in W)
d=int(sys.argv[3]);seen=set();count=0
for l in sys.stdin:
 v=list(map(int,l.split()))
 assert len(v)==1017 and all(a<b and b-a<=20 for a,b in zip(v,v[1:]))
 mask=sum(1<<ind[x] for x in v); k=(base^mask).bit_count()//2; assert k<=d
 count+=1;seen.add(mask)
data=''.join(f'{v:x}\n' for v in sorted(seen)).encode()
Path(f'global-near-{d}.txt.gz').write_bytes(gzip.compress(data,mtime=0))
print('radius',d,'total leaves',count,'unique',len(seen),'sha256',hashlib.sha256(data).hexdigest(),
 'distance',sorted(collections.Counter((base^x).bit_count()//2 for x in seen).items()))
