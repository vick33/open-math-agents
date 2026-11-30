"""Cross-check cyclic long-division words against residue intervals for every coset."""
from collections import Counter
import argparse, cmath, importlib.util, json, math, sys, time
from pathlib import Path
d=Path(__file__).parent
spec=importlib.util.spec_from_file_location("raw",d/"gaston-digit-hist.py")
raw=importlib.util.module_from_spec(spec);spec.loader.exec_module(raw)
ap=argparse.ArgumentParser()
ap.add_argument("--bases",nargs="+",type=int,required=True)
ap.add_argument("--max-prime",type=int,default=2000)
args=ap.parse_args()
try:
    import numpy as np
except ImportError:
    np=None
results={}
for base in args.bases:
    tic=time.monotonic(); total=0; cosets=0; tables=0; max_fft=0.; worst=[(0,None)]*4; max_float_checks=0
    for p in range(2,args.max_prime+1):
        if any(p%d==0 for d in range(2,math.isqrt(p)+1)) or base%p==0: continue
        total+=1
        visited=set()
        for start in range(1,p):
            if start in visited: continue
            r=start; residues=[]; digits=[]
            while r not in visited:
                visited.add(r);residues.append(r)
                digit,r=divmod(r*base,p);digits.append(digit)
            assert r==start
            count=len(residues);cosets+=1
            if np is not None:
                signal=np.zeros(p);signal[residues]=1
                spectrum=np.fft.fft(signal)
                error=abs(float(np.vdot(spectrum,spectrum).real)-p*count)
                assert error<1e-7*max(1,p*count)
                assert max(abs(spectrum[1:]))<=math.sqrt(p)+1e-8
                max_fft=max(max_fft,error);max_float_checks+=1
            for k in range(1,5):
                m=base**k
                actual=raw.cyclic_hist(digits,base,k)
                expected=Counter(m*r//p for r in residues)
                assert actual==expected,(p,start,k)
                delta=max((abs(x*m-count) for x in actual.values()),default=0)
                if len(actual)<m:delta=max(delta,count)
                if delta>worst[k-1][0]:
                    worst[k-1]=(delta,dict(prime=p,representative=start,period=count))
                tables+=1
        assert len(visited)==p-1
    results[base]=dict(primes=total,cosets=cosets,word_histograms=tables,numeric_parseval_checks=max_float_checks,maximum_absolute_numeric_parseval_error=max_fft,worst_discrepancy=[dict(k=k,numerator=dd,denominator=base**k,case=case) for k,(dd,case) in enumerate(worst,1)],seconds=round(time.monotonic()-tic,3))
print(json.dumps(results))
