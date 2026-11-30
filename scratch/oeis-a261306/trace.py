"""Compute and record complete zero-to-zero certificates for A261306."""
import argparse
import json
import math
import os
from pathlib import Path
import random
import sys
import time

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'deps'))
import flint

def first_nonunit(x,modulus,length):
    for start in range(0,length,128):
        end=min(length,start+128)
        product=1
        for d in range(start,end):
            product=(product*(x-d))%modulus
        if math.gcd(product,modulus)>1:
            for d in range(start,end):
                g=math.gcd(x-d,modulus)
                if g>1:
                    return d,g
            raise AssertionError("nonunit block had no nonunit entry")
    return None

def test_search():
    for m in range(2,34):
        for x in range(1,63):
            for size in {0,1,x//2,x}:
                expected=next(((d,math.gcd(x-d,m)) for d in range(size) if math.gcd(x-d,m)>1),None)
                assert first_nonunit(x,m,size)==expected
    rng=random.Random(261306)
    for _ in range(2200):
        m=rng.randrange(2,2**61)
        x=rng.randrange(1,2**70)
        size=rng.randrange(0,600)
        expected=next(((d,math.gcd(x-d,m)) for d in range(size) if math.gcd(x-d,m)>1),None)
        assert first_nonunit(x,m,size)==expected

def prime(m):
    return bool(flint.fmpz(m).is_prime())

def factor(m):
    factors=[(int(p),int(e)) for p,e in flint.fmpz(m).factor()]
    assert math.prod(p**e for p,e in factors)==m and all(prime(p) for p,e in factors)
    return factors

def atomic(path,data):
    staging=path.with_suffix(path.suffix+'.tmp')
    staging.write_text(json.dumps(data,separators=(',',':'))+'\n')
    os.replace(staging,path)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--count',type=int,default=80)
    parser.add_argument('--scan',type=int,default=8192)
    args=parser.parse_args()
    flint.ctx.threads=4
    test_search()
    out=ROOT/'cycles.jsonl'
    previous=[json.loads(line) for line in out.read_text().splitlines()] if out.exists() else []
    q=previous[-1]['output'] if previous else 17
    assert prime(q)
    f=out.open('a',buffering=1)
    for i in range(len(previous)+1,args.count+1):
        tic=time.monotonic()
        old=q
        x=q
        m=7*q+6
        events=[]
        while x and not prime(m):
            size=min(args.scan,x)
            step=first_nonunit(x,m,size)
            if step is not None:
                d,g=step
                event=dict(d=d,g=g)
            elif size==x:
                events.append(dict(all_unit_scan=x))
                break
            else:
                atomic(ROOT/'state.json',dict(cycle=i,input=old,x=x,m=m,stage='factor',events=len(events)))
                factors=factor(m)
                d=min(x%p for p,e in factors)
                if d==x:
                    events.append(dict(all_unit_factors=factors))
                    break
                g=math.gcd(x-d,m)
                event=dict(d=d,g=g,factors=factors)
            assert 0<=d<x and g>1 and g<=x-d
            old_n=(m-6*x-5)//6
            x-=d+g
            m-=6*(g-1)
            assert 6*(old_n+d+1)+5==m-6*x
            events.append(event)
        q=m
        record=dict(cycle=i,input=old,output=q,zero=(q-5)//6,prime=prime(q),x_remaining=x,events=events,seconds=round(time.monotonic()-tic,4))
        f.write(json.dumps(record,separators=(',',':'))+'\n')
        f.flush();os.fsync(f.fileno())
        atomic(ROOT/'state.json',dict(cycle=i,input=old,output=q,stage='complete',prime=record['prime']))
        print(i, q, len(events), record['seconds'], flush=True)
        if not record['prime']:
            print('composite terminal',factor(q),flush=True)
            return
    f.close()

if __name__=='__main__':
    main()
