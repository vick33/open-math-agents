#!/usr/bin/env python3
"""Compute distinct-prime Frobenius numbers and the entire genus with a certified infinite tail."""
from math import isqrt
from bisect import bisect_right
from pathlib import Path
import csv,gzip,hashlib,io,json,sys,time

def sieve(n):
    v=bytearray(b'\x01')*(n+1)
    v[0:2]=b'\x00\x00'
    for p in range(2,isqrt(n)+1):
        if v[p]: v[p*p::p]=b'\x00'*((n-p*p)//p+1)
    return v

def compute(x):
    B=8*x
    v=sieve(B)
    primes=[q for q in range(2,B+1) if v[q]]
    j=bisect_right(primes,B//2)
    first_unused=primes[j]
    # The odd/even masks are used to compare the largest gaps of each parity.
    mask=(1<<(B+1))-1
    evens=(4**(B//2+1)-1)//3
    odds=mask^evens
    reachable=1
    out=[]
    for p in reversed(primes[:j]):
        reachable |= (reachable<<p)&mask
        if p>x: continue
        missing=mask^reachable
        f=missing.bit_length()-1
        assert B-f>=first_unused
        fo=(missing&odds).bit_length()-1
        fe=(missing&evens).bit_length()-1
        g=missing.bit_count()
        base=(5*p+1)//2-bisect_right(primes,3*p)+bisect_right(primes,p-1)
        if p>2: assert fo>=3*p and f>=3*p and g>=base
        out.append((p,f,fo,fe,g,base))
    out.reverse()
    known=[6,9,27,45,45,57,75,81,87,105,123,135,135,165,169,189,195,209,231,237,267,267,267,315,315,333,345,363,369,405,411,429,441,465,483,485,525,525,535,555,579,579,609,611,645,657,687,705,715,717,721]
    assert [r[1] for r in out[:len(known)]]==known
    # Independent exhaustive enumeration with small local cutoff.
    for p,f,fo,fe,g,base in out[:10]:
        bound=250
        dp={0}
        for q in primes:
            if q>bound:break
            if q>=p:dp.update([q+t for t in dp if q+t<=bound])
        assert max(set(range(bound+1))-dp)==f and len(set(range(bound+1))-dp)==g
    text=io.StringIO()
    w=csv.writer(text,lineterminator='\n')
    w.writerow(['cutoff_prime','largest_gap','largest_odd_gap','largest_even_gap','genus','baseline'])
    w.writerows(out)
    data=text.getvalue().encode()
    file=Path(__file__).with_name('klove-census.csv.gz')
    file.write_bytes(gzip.compress(data,compresslevel=9,mtime=0))
    even_winners=[p for p,f,fo,fe,g,b in out if f%2==0]
    return dict(prime_cutoff=x,number_of_cutoffs=len(out),mask_limit=B,first_unused_prime=first_unused,
        latest_row=out[-1],uncompressed_csv_sha256=hashlib.sha256(data).hexdigest(),
        largest_even_gap_wins_at=even_winners,
        largest_extra_genus=max((g-b,p) for p,f,fo,fe,g,b in out if p>2),
        largest_excess_over_three_p=max((f-3*p,p) for p,f,fo,fe,g,b in out if p>2))

if __name__=='__main__': print(json.dumps(compute(int(sys.argv[1]) if len(sys.argv)>1 else 500000),indent=2))
