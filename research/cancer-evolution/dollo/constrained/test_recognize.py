"""Cross-check against binary tree enumeration, unrelated to closure."""

from functools import lru_cache
from itertools import permutations
from random import Random
from recognize import recognize, check


@lru_cache(None)
def trees(mask):
    if mask.bit_count() == 1:
        return [(mask,)]
    cases = []
    left = (mask - 1) & mask
    while left:
        right = mask ^ left
        if left < right:
            for a in trees(left):
                for b in trees(right):
                    cases.append(a + b + (mask,))
        left = (left - 1) & mask
    return cases


def catalogue(n):
    full = (1 << n) - 1
    allowed = [0] * (full + 1)
    for i, clades in enumerate(trees(full)):
        for gain in clades:
            allowed[gain] |= 1 << i
            for loss in clades:
                if loss & gain == loss:
                    allowed[gain ^ loss] |= 1 << i
    return allowed


def test(n, catalog, cases):
    answer = [0, 0]
    saved = tried = maxtrial = smaller = 0
    for cols in cases:
        choices = catalog[0]
        for s in cols:
            choices &= catalog[s]
        expected = bool(choices)
        stats = {}
        result = recognize(n, cols, stats)
        assert result[0] == expected and check(n, cols, result), (
            n,
            cols,
            result,
            expected,
        )
        if not expected:
            rows, traces = result[1]
            smaller += len(rows) < n
            assert not check(n, cols, (False, (rows, traces[:-1])))
        answer[int(expected)] += 1
        saved += stats["skipped"]
        tried += stats["trials"]
        maxtrial = max(maxtrial, stats["trials"])
    print(
        n,
        len(trees((1 << n) - 1)),
        answer,
        "trials",
        tried,
        "skips",
        saved,
        "max",
        maxtrial,
        "proper subset",
        smaller,
        flush=True,
    )


def orbits(n):
    pool = [x for x in range(1, 1 << n) if 1 < x.bit_count() < n - 1]
    maps = []
    for p in permutations(range(n)):
        maps.append(
            [
                1 << pool.index(sum(1 << p[j] for j in range(n) if x >> j & 1))
                for x in pool
            ]
        )
    used = bytearray(1 << len(pool))
    for bits in range(len(used)):
        if used[bits]:
            continue
        pos = [j for j in range(len(pool)) if bits >> j & 1]
        for move in maps:
            used[sum(move[j] for j in pos)] = 1
        yield [pool[j] for j in pos]


if __name__ == "__main__":
    rng = Random(3340)
    for n in range(1, 6):
        test(n, catalogue(n), orbits(n))
    for n in [6, 7, 8]:
        cat = catalogue(n)
        test(
            n,
            cat,
            (
                [rng.randrange(1 << n) for _ in range(rng.randrange(1, 14))]
                for _ in range(3000)
            ),
        )
