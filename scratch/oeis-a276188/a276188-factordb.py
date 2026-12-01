"""Read existing public factor hints for unresolved rows and validate exact products."""
from pathlib import Path
import json, math, sys, time, urllib.request
from runpy import run_path
here=Path(__file__).parent
maths=run_path(str(here/'a276188-census.py'))
cachefile=here/'a276188-factor-hints.json'
cache=json.loads(cachefile.read_text()) if cachefile.exists() else {}
def get(n):
    k=str(n)
    if k not in cache:
        url='https://factordb.com/api?query='+k
        with urllib.request.urlopen(url,timeout=18) as res:cache[k]=json.load(res)
        cachefile.write_text(json.dumps(cache,separators=(',',':'))+'\n')
        time.sleep(0.65)
    a=cache[k]
    if a['status'] not in ['FF','P','Prp']:return None
    fs=[(int(q),int(e)) for q,e in a['factors']]
    assert math.prod(q**e for q,e in fs)==n
    return fs
if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_text())
    out=Path(sys.argv[2])
    for n in data['unresolved']:
        H,P=maths['nums'](n);w=(P&-P).bit_length()-1
        fs=[get(H),get(P>>w)]
        if any(f is None for f in fs):
            print(n,'incomplete',flush=True);continue
        row=dict(n=n,H=H,P=P,v2=w,k=H*H+2*P*P,factors=fs,counts=[math.prod(2*e+1 for _,e in f) for f in fs],certified=True,source='FactorDB hints, primality must be certified independently')
        with out.open('a') as f:f.write(json.dumps(row,separators=(',',':'))+'\n')
        print(n,row['counts'],flush=True)
