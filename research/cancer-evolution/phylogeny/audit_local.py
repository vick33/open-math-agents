from pathlib import Path
from itertools import combinations
from functools import lru_cache
from audit import pivot_orbits
import sys


def eligible(n):
    if n == 9:
        # unordered at most three blocks
        def partitions(t):
            if not t:
                yield ()
                return
            for blocks in partitions(t - 1):
                bit = 1 << (t - 1)
                if len(blocks) < 3:
                    yield blocks + (bit,)
                for j in range(len(blocks)):
                    yield blocks[:j] + (blocks[j] | bit,) + blocks[j + 1 :]

        return {tuple(sorted(p)) for p in partitions(n)}
    # Two singleton blocks and a bipartition of all remaining leaves.
    full = (1 << n) - 1
    pivots = set()
    for x, y in combinations(range(n), 2):
        rest = full ^ (1 << x) ^ (1 << y)
        s = rest
        while s:
            if s.bit_count() >= 2 and (rest ^ s).bit_count() >= 2:
                pivots.add(tuple(sorted((1 << x, 1 << y, s, rest ^ s))))
            s = (s - 1) & rest
    return pivots


def count(n, path, pivots):
    if n == 10:
        return pivot_orbits(path, 4)[0]
    lines = path.read_text().splitlines()
    _, order, *splits = map(int, lines[0].split())
    allbits = (1 << n) - 1
    assert len(lines) == order + 1

    def respects(p):
        for s in splits:
            cross = 0
            for g in p:
                if g & s and g & ~s:
                    cross += 1
                    if cross > 1:
                        return False
        return True

    # Verify the listed automorphisms preserve every split. Rebuild the
    # restricted pivot orbits directly without relying on packed keys.
    maps = []
    for x in lines[1:]:
        perm = list(map(int, x.split()))
        assert sorted(perm) == list(range(n))
        images = [0] * (allbits + 1)
        for z in range(1, allbits + 1):
            bit = z & -z
            images[z] = images[z ^ bit] | 1 << perm[bit.bit_length() - 1]
        assert set(splits) == {
            images[t] if not images[t] & 1 else allbits ^ images[t] for t in splits
        }
        maps.append(images)
    remain = {p for p in pivots if not respects(p)}
    k = 0
    while remain:
        p = remain.pop()
        for m in maps:
            remain.discard(tuple(sorted(m[x] for x in p)))
        k += 1
    return k


if __name__ == "__main__":
    for n in (9, 10, 12):
        piv = eligible(n) if n != 10 else None
        for f in sorted(Path(str(n)).glob("shape*.txt")):
            print(n, f.stem, count(n, f, piv), flush=True)
