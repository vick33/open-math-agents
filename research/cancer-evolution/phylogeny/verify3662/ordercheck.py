"""Cross-check rooted avoidance vs two independent decision recursions."""

import itertools
from random import Random
from functools import lru_cache


def masks(column):
    return tuple(
        sum(1 << i for i, v in enumerate(column) if v == s) for s in sorted(set(column))
    )


def active(order):
    result = []
    for p in order:
        earlier = 0
        for u in p:
            if earlier and u.bit_count() > 1:
                result.append((u, earlier))
            earlier |= u
    return result


def rooted(n, order):
    needs = active(order)

    def rec(S):
        T = S & -S
        if S == T:
            return True
        while True:
            old = T
            for u, v in needs:
                if v & S and u & T:
                    T |= u & S
            if T == S:
                return False
            if T == old:
                break
        # A union of the other components may be handled in a second call.
        return rec(T) and rec(S ^ T)

    return rec((1 << n) - 1)


def directly(n, order):
    needs = active(order)

    @lru_cache(None)
    def valid(s):
        # At this vertex any repeated block spanning both children
        # must not have a preceding state represented anywhere below it.
        sub = s & (s - 1)
        if not sub:
            return True
        t = sub
        while t:
            v = s ^ t
            if all(not (b & s and a & t and a & v) for a, b in needs):
                if valid(t) and valid(v):
                    return True
            t = (t - 1) & sub
        return False

    return valid((1 << n) - 1)


def hull(n, table):
    @lru_cache(None)
    def valid(s):
        sub = s & (s - 1)
        if not sub:
            return True
        for p in table:
            if sum(bool(x & s and x & ~s) for x in p) > 1:
                return False
        t = sub
        while t:
            if valid(t) and valid(s ^ t):
                return True
            t = (t - 1) & sub
        return False

    return valid((1 << (n - 1)) - 1)


def possible(n, table):
    out = 1 << (n - 1)

    def choices(p):
        states = [u for u in p if u.bit_count() > 1]
        rest = [u for u in p if u.bit_count() == 1]
        first = [u for u in states if u & out]
        for q in itertools.permutations([u for u in states if not u & out]):
            yield (*first, *q, *rest)

    return any(rooted(n, order) for order in itertools.product(*map(choices, table)))


def check():
    rng = Random(3587)
    runs = [0] * 4
    for n in range(5, 10):
        for _ in range(1500):
            r = rng.choice([3, 4, 5])
            k = r + 1 + rng.randrange(3)
            table = []
            for j in range(k):
                count = rng.randrange(2, r + 1)
                q = list(masks([rng.randrange(count) for x in range(n)]))
                rng.shuffle(q)
                table.append(tuple(q))
            ans = rooted(n, table)
            if ans != directly(n, table):
                raise RuntimeError(("rooted", table))
            runs[ans] += 1
            local = all(rooted(n, J) for J in itertools.combinations(table, r))
            if ans != local:
                raise RuntimeError(("local", table))
            answer = hull(n, table)
            if answer != possible(n, table):
                raise RuntimeError(("orientation", table))
            runs[2 + answer] += 1
    print("rooted false/true", runs[:2], "unrooted false/true", runs[2:])
    return runs


if __name__ == "__main__":
    check()
