"""Combine independent segmented prime lists at their two boundary comparisons."""
import argparse,collections,hashlib,json,math,random,subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
root=Path(__file__).parent
def prof(bits):
    runs=collections.Counter()
    at=0;prefix=0
    for i,b in enumerate(bits):
        if b:
            if prefix==i:prefix+=1
            at+=1
        elif at:runs[at]+=1;at=0
    if at:runs[at]+=1
    return (len(bits),prefix,at,runs)
def combine(A,B):
    a,ap,asuf,ah=A;b,bp,bs,bh=B;hist=ah+bh
    if asuf and bp:
        hist[asuf]-=1;hist[bp]-=1;hist[asuf+bp]+=1
    return a+b, ap+(bp if ap==a else 0), bs+(asuf if bs==b else 0),+hist
def naive(lo,hi):
    P=[]
    for n in range(lo,hi+1):
        if n>=2 and all(n%d for d in range(2,math.isqrt(n)+1)):
            P.append(n)
    return P
def direct(P):
    gaps=[y-x for x,y in zip(P,P[1:])]
    return [prof([a>=b for a,b in zip(gaps,gaps[1:])]),prof([a>b for a,b in zip(gaps,gaps[1:])])]
def description(h):
    left,pref,suf,H=h
    d=max(H,default=0)
    streaks=[sum((l-j+1)*v for l,v in H.items() if l>=j) for j in range(1,d+1)]
    cuts=sum(((l+1)//2)*v for l,v in H.items())
    bounds=[sum((1 if j%2==0 else -1)*x for j,x in enumerate(streaks[:i])) for i in range(1,d+1)]
    assert all((u>=cuts if i%2==0 else u<=cuts) for i,u in enumerate(bounds)) and (not bounds or bounds[-1]==cuts)
    return dict(cuts=cuts,comparison_streak_counts=streaks,run_histogram=dict(sorted(H.items())),bonferroni=bounds)
def go(alg,workers):
    exe=root/("prime-gap-"+alg+".bin")
    cmd=["c++","-std=c++20","-O3","-march=native"]
    if alg=="gaston":cmd+=["-DGASTON"]
    subprocess.run([*cmd,str(root/"prime-gap-shard.cpp"),"-o",str(exe)],check=True)
    def job(r):
        raw=subprocess.check_output([str(exe),*map(str,r)],text=True)
        a,b,c=([int(x) for x in l.split()] for l in raw.splitlines())
        def parse(v):
            n,pre,suf,k,*h=v
            assert len(h)==2*k
            return n,pre,suf,collections.Counter(dict(zip(h[::2],h[1::2])))
        return a,parse(b),parse(c)
    rng=random.Random(331544)
    cases=[(0,20),(15,19),(14,14),(17,17),(300,930)]+[(lo,lo+217) for lo in (rng.randint(2,10**6) for _ in range(35))]
    for lo,hi in cases:
        row,s,w=job((lo,hi));p=naive(lo,hi);assert row[0]==len(p) and [s,w]==direct(p)
        assert row[3]==sum(p) and row[4:]==p[:2]+p[-2:]
    # Merging arbitrary Boolean fragments must match their direct profiles.
    for _ in range(500):
        a,b=([rng.randrange(2) for _ in range(rng.randrange(90))] for t in range(2))
        assert combine(prof(a),prof(b))==prof(a+b)
    endpoints=[10**j for j in range(2,11)]
    # Include two primes at both ends of each research shard.
    ranges=[];old=1
    for point in endpoints:
        for lo in range(old+1,point+1,10000000):
            ranges.append((lo,min(point,lo+9999999)))
        old=point
    reports={};n=ties=xor=psum=0;prev=None;S=W=prof([])
    with ThreadPoolExecutor(workers) as pool:
        for (lo,hi),(a,s,w) in zip(ranges,pool.map(job,ranges)):
            count,inside_ties,x,y,p,q,u,v=a
            assert count>=2
            if prev:
                g1=prev[1]-prev[0];g2=p-prev[1];g3=q-p
                S=combine(S,prof([g1>=g2,g2>=g3]));W=combine(W,prof([g1>g2,g2>g3]))
                ties+=int(g1==g2)+int(g2==g3)
            S=combine(S,s);W=combine(W,w);prev=(u,v)
            n+=count;ties+=inside_ties;xor^=x;psum+=y
            if hi in endpoints:
                ss,ww=description(S),description(W)
                assert S[0]==W[0]==n-2 and 0<=ss["cuts"]-ww["cuts"]<=ties
                assert ss["comparison_streak_counts"][0]-ww["comparison_streak_counts"][0]==ties
                reports[hi]=dict(primes=n,last_prime=v,sum=psum,xor=xor,ties=ties,strict=ss,weak=ww)
                print(hi,n,ties,ss["cuts"],ww["cuts"],flush=True)
    assert n==455052511
    data=json.dumps(reports,sort_keys=True,separators=(",",":")).encode()
    (root/("prime-gap-"+alg+".json")).write_bytes(data)
    print("JSON SHA256",hashlib.sha256(data).hexdigest())
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("algorithm",choices=("gaston","beauty"))
    p.add_argument("--workers",type=int,default=16)
    a=p.parse_args();go(a.algorithm,a.workers)
