"""Construct one consecutive three-almost-prime pair at each requested distance."""
from pathlib import Path
import ast, concurrent.futures, json, os, subprocess, sys
import gmpy2

D=Path(__file__).parent
GP=str(D/"crt-tools/sysroot/usr/bin/gp")
def primes_upto(n):
    v=bytearray(b"\1")*(n+1)
    v[0:2]=b"\0\0"
    for p in range(2,int(n**0.5)+1):
        if v[p]: v[p*p::p]=b"\0"*((n-p*p)//p+1)
    return [i for i in range(2,n+1) if v[i]]
PRIMES=primes_upto(20000)

def constructive(h):
    core=[p for p in PRIMES if p>2 and h%p]
    left,right=(2,core[0]) if h%2 else tuple(core[:2])
    A,B=left**2,right**2
    factors=[[] for _ in range(h)]
    a,M=0,1
    def add(res,mod):
        nonlocal a,M
        a+=M*((res-a)*pow(M,-1,mod)%mod)
        M*=mod
    used=set()
    for p in PRIMES:
        if p>max(23,h): break
        if all(len(row)>=4 for row in factors[1:]): break
        e=1
        while p**(e+1)<=2*h: e+=1
        if p in [left,right]: e=max(e,3)
        mod=p**e
        best=None
        for r in range(mod):
            if p==left:
                if r%A or r%(p**3)==0 or (r+h)%p==0: continue
            elif p==right:
                if (r+h)%B or (r+h)%(p**3)==0 or r%p==0: continue
            elif r%p==0 or (r+h)%p==0: continue
            entries=[]
            for j in range((-r-1)%p+1,h,p):
                need=4-len(factors[j])
                if need<=0: continue
                v=1
                while v<min(e,need) and (r+j)%(p**(v+1))==0: v+=1
                entries.append((j,v))
            score=sum(12*v+(v==4-len(factors[j]))*2 for j,v in entries)
            if best is None or score>best[0]: best=score,r,entries
        assert best is not None
        score,r,entries=best
        if not score and p not in [left,right,2]: continue
        add(r,mod); used.add(p)
        for j,v in entries: factors[j].extend([p]*v)
    spare=(p for p in PRIMES if p>h and p not in used and p not in (left,right))
    for j in range(1,h):
        need=4-len(factors[j])
        if need:
            p=next(spare)
            add(-j,p**need);factors[j].extend([p]*need)
    assert a%A==0 and (a+h)%B==0 and M%A==0 and M%B==0
    start1,step1=a//A,M//A
    start2,step2=(a+h)//B,M//B
    wheel=[]
    for p in PRIMES:
        for initial,step in [(start1,step1),(start2,step2)]:
            if step%p:
                wheel.append((p,-initial*pow(step,-1,p)%p))
            else:
                assert initial%p, (h,p)
    batch=100000
    for base in range(0,20000000,batch):
        valid=bytearray(b"\1")*batch
        for p,r in wheel:
            j=(r-base)%p
            if j<batch: valid[j::p]=b"\0"*((batch-1-j)//p+1)
        for j,ok in enumerate(valid):
            if not ok: continue
            t=base+j
            q=start1+t*step1
            if not gmpy2.is_prime(q,22): continue
            s=start2+t*step2
            if gmpy2.is_prime(s,22):
                m=a+t*M
                for jj,row in enumerate(factors[1:],1):
                    assert len(row)==4 and (m+jj)%(row[0]*row[1]*row[2]*row[3])==0
                return dict(h=h,m=str(m),left_core=left,right_core=right,left_prime=str(q),right_prime=str(s),t=t,shift_bits=M.bit_length(),interior=factors[1:])
    raise RuntimeError(("search budget",h,M.bit_length()))
def certify(n):
    command=f'c=primecert({n});if(primecertisvalid(c),print(c),print("FAILED"))\nquit\n'
    result=subprocess.run([GP,"-q","-f","-s","140M"],input=command,text=True,capture_output=True,timeout=420)
    text=result.stdout.strip()
    if not text or not (text[0].isdigit() or text[0]=="["):
        raise ValueError(result.stderr[:170])
    cert=ast.literal_eval(text)
    assert (cert if isinstance(cert,int) else cert[0][0])==int(n)
    return cert
def solve(h):
    out=D/f"crt-gap-{h}.json"
    if out.is_file():
        prior=json.loads(out.read_text());assert prior["h"]==h and "right_certificate" in prior
        return h,"existing"
    record=constructive(h)
    record["left_certificate"]=certify(record["left_prime"])
    record["right_certificate"]=certify(record["right_prime"])
    temp=out.with_suffix(".tmp")
    temp.write_text(json.dumps(record,separators=(",",":"))+"\n");temp.replace(out)
    return h,len(record["m"]),record["t"]
if __name__=="__main__":
    with concurrent.futures.ProcessPoolExecutor(int(sys.argv[1])) as pool:
        for result in concurrent.futures.as_completed([pool.submit(solve,int(h)) for h in sys.argv[2:]]):
            try: print(*result.result(),flush=True)
            except Exception as e: print("ERROR",repr(e),flush=True)
