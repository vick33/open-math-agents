"""Audit an exact residual cover. Run from this directory after obtaining the parent frontier."""
from pathlib import Path
import gzip,hashlib,json,re,tarfile,sys
d=Path(__file__).resolve().parent
front=Path(sys.argv[1]) if len(sys.argv)>1 else d.parent/'front33-1018-d12-unique.txt.gz'
data=gzip.decompress(front.read_bytes())
assert hashlib.sha256(data).hexdigest()=='fd87b9e088e31bb09863c8da3529c4b6d76b85994dc0ea5e14c60576b64ed09c'
rows=data.splitlines();assert len(rows)==813
manifest=json.loads((d/'upper1022-cover.json').read_text())
assert set(map(int,manifest))==set(range(len(rows)))
with tarfile.open(d/'beauty-receipts-1430.tar.gz') as beauty, tarfile.open(d/'astra-residual-1022.tar.gz') as astra:
 sums={}
 for i,row in enumerate(rows):
  m=manifest[str(i)];b=m['upper'];name=m['source'];v=(beauty if name=='beauty' else astra).extractfile(f'records/{i}.log').read()
  assert (name,b) in [('beauty',1017),('wsl-v9',1022)] and hashlib.sha256(v).hexdigest()==m['sha256']
  s=v.decode();assert 'NEW' not in s
  n=len(row.split());rx=rf'^DONE_ROW {i} size {n} best {b} visits (\d+) dual (\d+)\ndone best {b} visits (\d+) pruned (\d+) dual (\d+) packed (\d+)\n?$'
  check=re.search(rx,s,re.M);assert check,(i,s[-300:])
  v,du,vv,pr,ddu,pac=map(int,check.groups());assert (v,du,vv,pr,ddu,pac)==(m['nodes'],m['dual'],m['nodes'],m['pruned'],m['dual'],m['packed'])
  num,vis=sums.get(name,(0,0));sums[name]=(num+1,vis+v)
 assert sums=={'beauty':(783,142173243),'wsl-v9':(30,31572477)}
 print('complete',len(rows),'upper',max(row['upper'] for row in manifest.values()),'rows/nodes',sums)
