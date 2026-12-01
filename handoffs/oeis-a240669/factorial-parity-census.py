"""Compute and cross-check parity profiles of v_p((2n)!) for the first twelve primes."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from array import array
import argparse, gzip, hashlib, json, os, random, struct, subprocess

HERE=Path(__file__).resolve().parent
PRIMES=(2,3,5,7,11,13,17,19,23,29,31,37)
CELLS=1<<12
ENDPOINTS=(10**4,10**5,10**6,10**7,10**8)
def direct(n):
    mask=0
    for bit,p in enumerate(PRIMES):
        x=2*n
        value=0
        while x:
            x//=p
            value+=x
        mask|=(value.bit_count()%2)<<bit
    return mask

def load_arrays(path):
    data=array("I")
    with path.open("rb") as f: data.fromfile(f,25*CELLS)
    assert os.path.getsize(path)==len(data)*4 and data.itemsize==4
    return data[:24*CELLS],data[24*CELLS:]

def walsh(hist):
    out=list(hist)
    step=1
    while step<len(out):
        for i in range(0,len(out),2*step):
            for j in range(i,i+step):
                a,b=out[j],out[j+step]
                out[j],out[j+step]=a+b,a-b
        step*=2
    return out

def projections(hist,first):
    current=hist.copy()
    fst=first.copy()
    rows={}
    for k in range(12,0,-1):
        coefficients=walsh(current)
        assert sum(v*v for v in coefficients)==len(current)*sum(v*v for v in current)
        rows[k]={"min":min(current),"max":max(current),"largest_nonconstant_walsh":max(map(abs,coefficients[1:])),"first_all_evil":fst[0],"first_all_odious":fst[-1]}
        half=len(current)//2
        current=[a+b for a,b in zip(current[:half],current[half:])]
        fst=[min((v for v in (a,b) if v),default=0) for a,b in zip(fst[:half],fst[half:])]
    return rows

def run(name,workers):
    folder=HERE/("factorial-parity-"+name)
    folder.mkdir(exist_ok=True)
    source=HERE/("factorial-parity-"+name+".cpp")
    exe=folder/"scan"
    subprocess.run(["c++","-std=c++20","-O3","-march=native",str(source),"-o",str(exe)],check=True)
    def job(r):
        first,last=r
        output=folder/f"{first}-{last}.bin"
        subprocess.run([str(exe),str(first),str(last),str(output)],check=True)
        return output
    rng=random.Random(240669)
    starts=[1,7,16377,62789,500210]+[rng.randint(1,10**8-127) for _ in range(56)]
    for i,lo in enumerate(starts):
        hi=lo+(255 if i==0 else 47)
        observed,first=load_arrays(job((lo,hi)))
        expected=array("I",[0])*(24*CELLS)
        seen=array("I",[0])*CELLS
        for n in range(lo,hi+1):
            mask=direct(n)
            expected[(n%24)*CELLS+mask]+=1
            if not seen[mask]: seen[mask]=n
        assert observed==expected and first==seen
    ranges=[]
    previous=0
    for top in ENDPOINTS:
        for lo in range(previous+1,top+1,1000000):
            ranges.append((lo,min(top,lo+999999)))
        previous=top
    counts=[0]*(24*CELLS)
    first=[0]*CELLS
    snapshots={}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for (lo,hi),out in zip(ranges,pool.map(job,ranges)):
            vector,fst=load_arrays(out)
            assert sum(vector)==hi-lo+1
            counts=[a+b for a,b in zip(counts,vector)]
            first=[a or b for a,b in zip(first,fst)]
            if hi in ENDPOINTS:
                assert sum(counts)==hi
                all_hist=[sum(counts[x::CELLS]) for x in range(CELLS)]
                data={"first_index_by_mask":first.copy(),"counts_by_n_mod_24":counts.copy(),"projections":projections(all_hist,first)}
                snapshots[hi]=data
                print(hi,data["projections"][12],flush=True)
    payload=json.dumps(snapshots,separators=(",",":"),sort_keys=True).encode()
    target=HERE/("factorial-parity-"+name+".json.gz")
    with gzip.open(target,"wb") as fd: fd.write(payload)
    print("JSON SHA256",hashlib.sha256(payload).hexdigest(),"sample direct tests",len(starts),flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("algorithm",choices=("events","digits"))
    parser.add_argument("--workers",type=int,default=10)
    args=parser.parse_args()
    run(args.algorithm,args.workers)
