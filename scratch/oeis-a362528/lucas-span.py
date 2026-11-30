"""Exact bounded-span search for four representations as a Lucas number plus a square."""
import argparse, bisect, importlib.util, itertools, json, math, sys, time
from pathlib import Path
from collections import Counter
directory=Path(__file__).resolve().parent
def read_component(name):
    spec=importlib.util.spec_from_file_location(name,directory/(name+".py"))
    module=importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module
divisors=read_component("gaston-divisors").bounded_divisors
four=read_component("beauty-close-four").has_close_four
old_limit=11257809397893154697965076711096816595293643
def primes_to(n):
    sieve=bytearray([1])*(n+1)
    sieve[:2]=bytes(2)
    for p in range(2,math.isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if sieve[p]]
def small_factors(numbers, bound):
    numbers=set(numbers)-{0,1}
    whole=math.prod(numbers)
    primes=primes_to(bound)
    selected=[]
    for i in range(0,len(primes),128):
        batch=primes[i:i+128]
        common=math.gcd(whole,math.prod(batch))
        if common>1: selected.extend(p for p in batch if common%p==0)
    factors={1:Counter()}
    for value in numbers:
        rem=value
        fac=Counter()
        for p in selected:
            while rem%p==0:
                fac[p]+=1
                rem//=p
            if rem==1: break
        factors[value]=fac
    return factors
def search(span,cap,part=0,parts=1,multiplicity=4):
    assert span>=1 and cap>=3 and 0<=part<parts and multiplicity in (3,4)
    start=time.monotonic()
    lucas=[2,1]; fib=[0,1]
    while lucas[-1]+lucas[-2]<=cap:
        lucas.append(lucas[-1]+lucas[-2]);fib.append(fib[-1]+fib[-2])
    ordered=sorted(lucas)
    partial=small_factors(lucas+fib+[5],span)
    mod=64*3*5*7*11
    squares=bytearray(mod)
    for a in range(mod): squares[a*a%mod]=1
    counts=Counter(); hits=set(); largest=0; exabove=None
    for j in range(2,len(lucas)):
        if j%parts!=part: continue
        for i in range(j%2,j,2):
            a=(i+j)//2; b=(j-i)//2
            diff=lucas[j]-lucas[i]
            if b%2:
                u,v=lucas[a],lucas[b]; extra=1
            else:
                u,v=fib[a],fib[b]; extra=5
            assert diff==u*v*extra
            fac=partial[u]+partial[v]+partial[extra]
            counts["index_pairs"]+=1
            for d in divisors(tuple(sorted(fac.items())),min(span,math.isqrt(diff))):
                assert diff%d==0
                e=diff//d
                if (d-e)%2: continue
                y=(e-d)//2
                t=lucas[j]+y*y
                if t>cap: continue
                assert t==lucas[i]+(y+d)**2
                counts["admissible_pairs"]+=1
                largest=max(largest,t)
                if t>=old_limit:
                    counts["at_or_above_old_range"]+=1
                    if exabove is None: exabove=[t,i,j,y,d]
                # Other roots in a qualifying group containing this pair lie between these endpoints.
                lo=bisect.bisect_left(ordered,t-(y+span)**2)
                hi=bisect.bisect_right(ordered,t-max(0,y+d-span)**2)
                if hi-lo<multiplicity: continue
                roots=[]
                for l in ordered[lo:hi]:
                    rem=t-l
                    if squares[rem%mod]:
                        root=math.isqrt(rem)
                        if root*root==rem: roots.append(root)
                if len(roots)<multiplicity: continue
                roots.reverse()
                inside=four(roots,span) if multiplicity==4 else any(roots[k+2]-roots[k]<=span for k in range(len(roots)-2))
                if inside: hits.add(t)
    return dict(span=span,cap=cap,multiplicity=multiplicity,partition=part,partitions=parts,max_lucas_index=len(lucas)-1,counts=dict(counts),largest_pair_total=largest,first_pair_beyond_old=exabove,witnesses=sorted(hits),elapsed_seconds=round(time.monotonic()-start,3))
if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("span",type=int)
    ap.add_argument("--cap",type=int)
    ap.add_argument("--part",type=int,default=0)
    ap.add_argument("--parts",type=int,default=1)
    ap.add_argument("--multiplicity",type=int,default=4)
    args=ap.parse_args()
    print(json.dumps(search(args.span,args.cap or 4*args.span**8,args.part,args.parts,args.multiplicity)),flush=True)
