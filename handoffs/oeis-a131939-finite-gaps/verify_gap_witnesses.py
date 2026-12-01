"""Verify the finite gap witnesses using arithmetic and replayable primality certificates."""
import concurrent.futures
import gzip
import json
import math
import os
import subprocess
import sys
from pathlib import Path

def omega(n):
    k=0
    d=2
    while d*d<=n:
        while n%d==0: k+=1; n//=d
        d=3 if d==2 else d+2
    return k+(n>1)

def safe_tree(value):
    if type(value) is int: return True
    return isinstance(value,list) and all(safe_tree(x) for x in value)

def check_record(item):
    h,m=item["h"],int(item["m"])
    assert type(h) is int and h>=1 and m>=1
    if "interior" not in item:
        assert m+h<=10**12
        assert omega(m)==3 and omega(m+h)==3
        assert all(omega(m+j)!=3 for j in range(1,h))
        return 0
    assert len(item["interior"])==h-1
    for j,row in enumerate(item["interior"],1):
        assert len(row)==4 and all(type(f) is int and f>=2 for f in row)
        assert (m+j)%math.prod(row)==0
    commands=[]
    for side,target in (("left",m),("right",m+h)):
        core=item[side+"_core"]
        q=int(item[side+"_prime"])
        cert=item[side+"_certificate"]
        assert type(core) is int and core<10**6 and omega(core)==1
        assert core*core*q==target and q>1
        assert safe_tree(cert) and (cert if type(cert) is int else cert[0][0])==q
        commands.append("print(primecertisvalid("+json.dumps(cert,separators=(",",":"))+"))")
    gp=os.environ.get("PARI_GP","gp")
    run=subprocess.run([gp,"-q","-f","-s","140M"],text=True,input="\n".join(commands+["quit",""]),capture_output=True,timeout=600)
    assert run.returncode==0 and run.stdout.split()==["1","1"], (h,run.stderr[:300])
    return 2

def main():
    maximum=int(sys.argv[1])
    with gzip.open(sys.argv[2],"rt") as source: witnesses=json.load(source)
    assert [r["h"] for r in witnesses]==list(range(1,maximum+1))
    with concurrent.futures.ProcessPoolExecutor(int(sys.argv[3])) as pool:
        certs=sum(pool.map(check_record,witnesses))
    print("verified all gaps 1 through",maximum,"with",certs,"large-prime certificates;",maximum-certs//2,"ordinary factorization witnesses",flush=True)
if __name__=="__main__":main()
