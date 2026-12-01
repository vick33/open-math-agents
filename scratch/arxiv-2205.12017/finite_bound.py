"""Exact union bound for failures of strong sequencings when m = 2q+s <= 3q."""
import argparse
import json
from fractions import Fraction
from functools import lru_cache


def rotate(x,m,k):
    whole=(1<<m)-1
    return ((x<<k)|(x>>(m-k))) & whole


def canonical(m,rows):
    return min(tuple(sorted(rotate(mask,m,k) for mask in rows)) for k in range(m))


@lru_cache(maxsize=50000)
def exposure(m,rows):
    """Minimize over sound ways of conditioning successive distinct-position labels."""
    whole=(1<<m)-1

    @lru_cache(None)
    def visit(seen,remaining):
        best=Fraction(1)
        for i,row in enumerate(rows):
            if not (remaining >> i) & 1:
                continue
            for mask in (row,whole ^ row):
                nxt=seen | mask
                if nxt!=seen:
                    value=visit(nxt,remaining ^ (1<<i)) / (m-nxt.bit_count()+1)
                    best=min(best,value)
        return best
    return visit(0,(1<<len(rows))-1)


def cover_families(q,s,length):
    m=2*q+s
    target=(1<<length)-1
    runs=[rotate((1<<(s+1))-1,m,(i-1)%m) & target for i in range(m)]
    starts=[i for i in range(m) if runs[i]]
    suffix=[0]*(len(starts)+1)
    for i in reversed(range(len(starts))):
        suffix[i]=suffix[i+1] | runs[starts[i]]

    def enumerate_at(i,chosen,covered):
        if covered==target:
            if all(any((runs[p]>>j)&1 and sum((runs[r]>>j)&1 for r in chosen)==1
                       for j in range(length)) for p in chosen):
                yield chosen
            return
        if i==len(starts) or covered|suffix[i]!=target:
            return
        yield from enumerate_at(i+1,chosen,covered)
        p=starts[i]
        if (runs[p] & ~covered) and ((p-1)%m not in chosen) and ((p+1)%m not in chosen):
            yield from enumerate_at(i+1,chosen+(p,),covered|runs[p])

    yield from enumerate_at(0,(),0)


def bound(q,s,length,with_q):
    m=2*q+s
    assert 1<=s<=q and 1<=length<=m
    mask=(1<<s)-1
    families=0
    total=Fraction()
    for chosen in cover_families(q,s,length):
        masks=[rotate(mask,m,p) for p in chosen]
        if with_q:
            masks.append((1<<q)-1)
        total+=exposure(m,canonical(m,set(masks)))
        families+=1
    return total,families


def row(q,s,full_length=None):
    m=2*q+s
    length=m if full_length is None else full_length
    short=Fraction(m,2*(m-q+1))
    mixed,nmixed=bound(q,s,q-1,True)
    full,nfull=bound(q,s,length,False)
    value=short+m*mixed/2+full
    return {'q':q,'s':s,'length':length,'short':str(short),'mixed_per_start':str(mixed),
            'all_cuts':str(full),'mixed_families':nmixed,'full_families':nfull,
            'upper':str(value),'below_one':value<1}


if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('q',type=int)
    args.add_argument('s',type=int)
    args.add_argument('--length',type=int)
    opt=args.parse_args()
    print(json.dumps(row(opt.q,opt.s,opt.length)))
