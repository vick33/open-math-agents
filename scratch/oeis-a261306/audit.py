"""Independently replay complete cycle certificates in original sequence coordinates."""
from pathlib import Path
import json
import math
import sys
import time

root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'deps'))
import flint

def check(rows):
    initial=[17]
    a=1
    for n in range(1,2000001):
        if a==0 and n!=2:
            initial.append(6*n+5)
        a=abs(a-math.gcd(a,6*n+5))
    assert initial==[17]+[r['output'] for r in rows[:len(initial)-1]]
    prior=17;count=0;direct=0;factor_skips=0;risky=0
    for num,row in enumerate(rows,1):
        assert row['cycle']==num and row['input']==prior
        n=(prior-5)//6+1
        x=prior
        for e in row['events']:
            m=6*(n+x)+5
            if 'd' not in e:
                if 'all_unit_scan' in e:
                    assert e['all_unit_scan']==x
                    assert all(math.gcd(x-j,6*(n+j)+5)==1 for j in range(x))
                else:
                    fs=e['all_unit_factors']
                    assert all(flint.fmpz(p).is_prime() for p,k in fs)
                    assert math.prod(p**k for p,k in fs)==m
                    assert all(p>x for p,k in fs)
                break
            d,g=e['d'],e['g']
            assert 0<=d<x and g>1
            if 'factors' in e:
                fs=e['factors']
                assert all(k>0 and flint.fmpz(p).is_prime() for p,k in fs)
                assert math.prod(p**k for p,k in fs)==m
                assert all(x%p>=d for p,k in fs)
                factor_skips+=1
            else:
                assert all(math.gcd(x-j,6*(n+j)+5)==1 for j in range(d))
                direct+=d
            assert g==math.gcd(x-d,6*(n+d)+5)
            n+=d+1
            x=abs(x-d-g)
            assert m-6*(g-1)==6*(n+x)+5
            risky+=((x+1)**2<=6*(n+x)+5)
            count+=1
        m=6*(n+x)+5
        assert m==row['output'] and n+x==row['zero'] and x==row['x_remaining']
        pr=bool(flint.fmpz(m).is_prime())
        assert pr==row['prime']
        assert not x or pr or 'd' not in row['events'][-1]
        assert m>x
        prior=m
    return dict(transitions=len(rows),prime_outputs=1+sum(r['prime'] for r in rows),
                end_index=rows[-1]['zero'],end_prime=prior,gcd_events=count,
                individual_skipped_steps_recomputed=direct,factor_skips=factor_skips,
                post_jump_square_barrier_failures=risky,direct_recurrence_through=2000000,
                flint_version=flint.__version__)

if __name__=='__main__':
    rows=[json.loads(line) for line in (root/'cycles.jsonl').read_text().splitlines()]
    receipt=check(rows)
    dest=root/'audit.json'
    dest.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))
