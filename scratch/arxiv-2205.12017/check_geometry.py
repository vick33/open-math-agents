"""Independent exact checks of the circle argument for strong coset sequencings."""
import json
from fractions import Fraction
from itertools import combinations
from math import comb, prod


def cuts_check():
    counts = {'arcs':0, 'matchings':0, 'start_patterns':0}
    for m in range(4,17):
        for size in range(1,m):
            for start in range(m):
                arc = {(start+i)%m for i in range(size)}
                forbidden = {(start+i)%m for i in range(-1,size)}
                for cut in range(m):
                    a = [(cut+1+i)%m for i in range(m)]
                    survives = any(set(a[j:j+m-size]).isdisjoint(arc)
                                   for j in range(size+1))
                    assert survives == (cut in forbidden)
                counts['arcs'] += 1
        for marks in range(1<<m):
            centers = [i for i in range(m) if marks >> i & 1]
            if any(min(j-i,m-j+i)<4 for i,j in combinations(centers,2)):
                continue
            bad = {(i+j)%m for i in centers for j in (-1,0,1)}
            assert all(any((i+j)%m not in bad for j in range(4)) for i in range(m))
            counts['matchings'] += 1
        for s in range(1,5):
            for t in range(2, min(5,m)+1):
                if s*t >= m:
                    continue
                for starts in combinations(range(m),t):
                    cut = next(b for a,b in zip(starts,(*starts[1:],starts[0]))
                               if (b-a)%m>s)
                    shifted = sorted((i-cut)%m for i in starts)
                    seen = set()
                    for j,a in enumerate(shifted,1):
                        fresh = set(range(a,a+s)) - seen
                        assert a+s-1 in fresh and a+s <= m
                        seen.update(fresh)
                        assert len(seen) <= j*s
                    counts['start_patterns'] += 1
    return counts


def matching_patterns(points):
    if not points:
        yield ()
        return
    a, *others = points
    for i,b in enumerate(others):
        for rest in matching_patterns(others[:i]+others[i+1:]):
            yield ((a,b),*rest)


def matching_probabilities():
    counts = {}
    for m in (8,10,12,14):
        hits = total = 0
        for pairs in matching_patterns(list(range(m))):
            total += 1
            centers = [a if b==a+1 else b for a,b in pairs if b==a+1 or (a==0 and b==m-1)]
            if any(min(abs(a-b),m-abs(a-b)) in (2,3) for a,b in combinations(centers,2)):
                hits += 1
        assert Fraction(hits,total) <= Fraction(2*m,(m-1)*(m-3))
        counts[m] = [hits,total]
    return counts


def rational_bounds():
    sharp = general = 0
    for q in range(5,401):
        m = 2*q+2
        assert Fraction(q+1,q+3) + Fraction(2*m,(m-1)*(m-3)) < 1
        sharp += 1
        for s in range(1,(q-6)//4+1):
            m = 2*q+s
            t = (q+s-1)//(s+1)
            assert t >= 5 and (t-1)*(s+1)<q-1<=t*(s+1)
            assert m>(2*t-1)*s and m<3*q
            bound = Fraction(comb(m,t),prod(m-j*s+1 for j in range(1,t+1)))
            assert Fraction(m,2*(m-q+1)) + bound < 1
            general += 1
    return {'sharp_q':sharp,'general_parameters':general}


if __name__ == '__main__':
    print(json.dumps({'circle':cuts_check(), 'marked_pairs':matching_probabilities(),
                      'bounds':rational_bounds()},sort_keys=True,indent=2))
