"""One PARI/GP process per factorization, with reproducible primality checks."""
import json, math, subprocess, sys
from pathlib import Path
from time import monotonic
here = Path(__file__).parent
gp = here/'pari-local/lib/usr/bin/gp'
if not gp.exists():gp = 'gp'
def factor(n,timeout=18):
    if n==1:return []
    code = ('default(parisizemax,500000000);\n'
            f'F=factor({n});if(prod(i=1,matsize(F)[1],F[i,1]^F[i,2])!={n},error("product"));'
            'if(!prod(i=1,matsize(F)[1],isprime(F[i,1])),error("primality"));'
            'print(Str(Vec(F[,1]),"|",Vec(F[,2])))\n')
    proc=subprocess.run([gp,'-q','-f'],input=code,capture_output=True,text=True,timeout=timeout)
    if '|' not in proc.stdout:raise RuntimeError(proc.stderr[-350:])
    a,b=proc.stdout.strip().split('|')
    return list(zip(json.loads(a),json.loads(b)))

def nums(n):
    h,p=1,0
    for _ in range(n):h,p=h+2*p,h+p
    return h,p

def go(lo,hi,filename):
    fn=Path(filename)
    known={}
    if fn.exists():
        for l in fn.read_text().splitlines():
            r=json.loads(l)
            if r.get('certified'):known[r['n']]=r
    for n in range(lo,hi+1):
        if n in known:continue
        row=dict(n=n);st=monotonic()
        h,p=nums(n);v=(p&-p).bit_length()-1;o=p>>v;row.update(H=h,P=p,v2=v)
        try:
            fs=[]
            for j,a in enumerate((h,o)):
                rem=a;f={}
                for d in range(1,n):
                    if d not in known or n%d:continue
                    for q,e in known[d]['factors'][j]:
                        while rem%q==0:rem//=q;f[q]=f.get(q,0)+1
                for q,e in factor(rem):f[q]=f.get(q,0)+e
                assert math.prod(q**e for q,e in f.items())==a
                fs.append(sorted(f.items()))
            cnt=[math.prod(2*e+1 for q,e in g) for g in fs]
            row.update(factors=fs,counts=cnt,certified=True,k=h*h+2*p*p)
            known[n]=row
        except (RuntimeError,subprocess.TimeoutExpired) as e:
            row.update(certified=False,reason=type(e).__name__)
        row['seconds']=round(monotonic()-st,3)
        with fn.open('a') as f:f.write(json.dumps(row,separators=(',',':'))+'\n')
        if not row['certified'] or n%20==0:print(n,row['certified'],row['seconds'],flush=True)
if __name__=='__main__':go(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
