"""Produce a complete Gaussian descent certificate for one x-range."""
from functools import lru_cache
import argparse, json, subprocess, time
from pathlib import Path
from math import prod
from runpy import run_path
here = Path(__file__).parent
gaussian_prime = lru_cache(None)(run_path(str(here/'gaston-gaussian-prime.py'))['gaussian_prime'])
admissible_coefficients = run_path(str(here/'beauty-admissible.py'))['admissible_coefficients']

def factor_batch(numbers):
    run = subprocess.run(['factor'], input='\n'.join(map(str,numbers))+'\n', text=True, capture_output=True, check=True)
    parsed = {}
    for line in run.stdout.splitlines():
        n, fs = line.split(':')
        parsed[int(n)] = tuple(map(int,fs.split()))
    assert set(numbers) == set(parsed)
    assert all(prod(fs)==n for n,fs in parsed.items())
    return parsed

def census(lo,hi):
    xs = [x for x in range(lo+(3-lo)%8,hi+1,8) if x%5!=4 and x%3!=1]
    result = []
    for k in range(0,len(xs),512):
        batch=xs[k:k+512]
        terms=factor_batch([n for x in batch for n in (x-1,x*x+x+1)])
        for x in batch:
            fs=sorted(terms[x-1]+terms[x*x+x+1])
            if len(set(fs))!=len(fs) or any(t%4==3 for t in fs):continue
            assert fs[0]==2
            fs=fs[1:]
            candidates=admissible_coefficients([(p,*gaussian_prime(p)) for p in fs])
            result.append([x,fs,candidates])
    return result

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('lo',type=int);p.add_argument('hi',type=int);p.add_argument('out')
    a=p.parse_args();t=time.monotonic();rows=census(a.lo,a.hi)
    result={'lo':a.lo,'hi':a.hi,'eligible':len(rows),'obstructed':sum(not r[2] for r in rows),'elapsed':round(time.monotonic()-t,3),'rows':rows}
    Path(a.out).write_text(json.dumps(result,separators=(',',':'))+'\n')
    print({k:v for k,v in result.items() if k!='rows'})
