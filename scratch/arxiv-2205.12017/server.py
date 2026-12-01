"""Independent exact sums for marked small arcs covering a coset sequencing cut."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import importlib.util
from itertools import combinations
import json
from pathlib import Path
import time


def function(file, name):
    s=importlib.util.spec_from_file_location(name,Path(__file__).parent/file)
    mod=importlib.util.module_from_spec(s)
    s.loader.exec_module(mod)
    return getattr(mod,name)


def mask(m,p,n):
    value=(1<<n)-1
    p%=m
    return ((value<<p)|(value>>(m-p))) & ((1<<m)-1)


def independent_bound(m, masks):
    whole=(1<<m)-1
    @lru_cache(None)
    def visit(seen, rows):
        choices=[1]
        for j,row in enumerate(rows):
            next_rows=rows[:j]+rows[j+1:]
            for arc in (row,whole-row):
                u=seen|arc
                if u>seen:
                    choices.append((m-u.bit_count()+1)*visit(u,next_rows))
        return max(choices)
    return visit(0,tuple(masks))


def mixed_chains(q,s):
    L=q-1
    def extend(path):
        p=path[-1]
        if p+s-1>=L-1:
            yield path
            return
        for d in range(2,s+2):
            nxt=p+d
            if nxt<=1 or len(path)>=2 and nxt-path[-2]<=s+1:
                continue
            yield from extend(path+(nxt,))
    for first in range(1-s,2):
        yield from extend((first,))


def mixed_by_subsets(q,s):
    # Every irredundant interval except the two ends has a private edge in the target.
    L=q-1
    target=(1<<L)-1
    def cutrows(p):
        return sum(1<<j for j in range(max(p-1,0),min(p+s,L)))
    choices=range(1-s,L+1)
    @lru_cache(None)
    def run(p):return cutrows(p)
    # Pairwise two-step starts differ by >=s+2, bounding the family size.
    max_k=2*((L+s-1)//(s+2)+1)
    for k in range(1,max_k+1):
        for chosen in combinations(choices,k):
            if chosen[0]>1 or chosen[-1]+s<L or any(b-a==1 for a,b in zip(chosen,chosen[1:])):
                continue
            once=0
            shared=0
            for p in chosen:
                shared |= once & run(p)
                once |= run(p)
            if once==target and all(run(p)&~shared for p in chosen):
                yield chosen


def full_by_combinations(m,s):
    a=s+1
    for k in range((m+a-1)//a,min(m//2,(2*m-1)//a)+1):
        # Anchor 0. Remove rotational repetitions by a canonical gap test.
        for rest in combinations(range(2,m-1),k-1):
            p=(0,)+rest
            g=tuple(y-x for x,y in zip(p,p[1:]+(m,)))
            if any(x<2 or x>a for x in g):
                continue
            if any(g[j-1]+g[j]<=a for j in range(k)):
                continue
            rots=[g[j:]+g[:j] for j in range(k)]
            if min(rots)!=g:
                continue
            yield p,m//sum(x==g for x in rots)


def value(q,s,mode):
    m=2*q+s
    if mode=='gaston':
        full=function('gaston-alspach-gap-orbits-reviewed.py','full_gap_orbits')
        product=independent_bound
        mix=mixed_chains
    else:
        full=full_by_combinations
        product=function('beauty-alspach-exposure.py','best_product')
        mix=mixed_by_subsets
    started=time.monotonic()
    def sum_terms(data,mixed):
        hist=Counter()
        n=0
        for starts,weight in data:
            rows=tuple(mask(m,p,s) for p in starts)
            if mixed:rows=rows+((1<<q)-1,)
            hist[product(m,rows)]+=weight
            n+=1
        return sum((Fraction(cnt,den) for den,cnt in hist.items()),Fraction()),sum(hist.values()),n
    mixed,nmix,_=sum_terms(((p,1) for p in mix(q,s)),True)
    circle,nfull,norbit=sum_terms(full(m,s),False)
    upper=Fraction(m,2*(m-q+1))+m*mixed/2+circle
    return {'q':q,'s':s,'mixed_per_start':str(mixed),'all_cuts':str(circle),
            'mixed_families':nmix,'full_families':nfull,'orbits':norbit,'upper':str(upper),
            'below_one':upper<1,'mode':mode,'elapsed':round(time.monotonic()-started,3)}


if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('mode',choices=['gaston','beauty'])
    args.add_argument('q',type=int)
    args.add_argument('s',type=int)
    opt=args.parse_args()
    print(json.dumps(value(opt.q,opt.s,opt.mode)),flush=True)
