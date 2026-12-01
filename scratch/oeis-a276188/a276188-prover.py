"""Produce ECPP certificates for large primes and Lucas certificates below 2^64."""
import json, sys, subprocess
from pathlib import Path
from math import gcd
here=Path(__file__).parent
gp=here/'pari-local/lib/usr/bin/gp'
if not gp.exists():gp='gp'

def batch(expressions):
    program='\n'.join('print('+e+')' for e in expressions)+'\n'
    r=subprocess.run([gp,'-q','-f','-s','192M'],input=program,text=True,capture_output=True,check=True)
    lines=r.stdout.splitlines()
    if len(lines)!=len(expressions):raise RuntimeError(r.stderr[-1200:])
    return [json.loads(l) for l in lines]

def prove(ps):
    tree={}
    ps=set(ps)
    large=sorted(p for p in ps if p>=2**64)
    for i in range(0,len(large),32):
        chunk=large[i:i+32]
        for p,c in zip(chunk,batch([f'lift(primecert({p}))' for p in chunk])):
            assert c and c[0][0]==p
            t=c[-1];ps.add((t[0]+1-t[1])//t[2]);tree[p]=['E',c]
    pending={p for p in ps if 1000<p<2**64}
    while pending:
        chunk=sorted(pending)
        pending=set()
        expressions=[f'Vec(factor({p}-1)[,1])' for p in chunk]
        for p,qs in zip(chunk,batch(expressions)):
            g=2
            while pow(g,p-1,p)!=1 or any(gcd(pow(g,(p-1)//q,p)-1,p)!=1 for q in qs):g+=1
            tree[p]=['L',g,qs]
            pending.update(q for q in qs if q>1000 and q not in tree)
    return tree

if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_text())
    ps={p for r in data['rows'] for fs in r['factors'] for p,e in fs}
    out=prove(ps)
    Path(sys.argv[2]).write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
    print(len(ps),len(out),sum(v[0]=='E' for v in out.values()))
