"""Exhaustive marker projection of a path of pairwise order implications."""

from itertools import combinations


def domains(m):
    for i in range(m):
        mask = (1 << (m + 1)) - 1
        low = (1 << (i + 1)) - 1
        must = (1 << i) | (1 << (i + 1))
        if i == 1:
            must |= 1
        if i == m - 2:
            must |= 1 << m
        yield [
            (low & ~h, mask & ~low & ~h)
            for h in range(mask + 1)
            if h.bit_count() <= 2 and not (must & h)
        ]


def check(m, skip):
    choices = list(domains(m))
    counts = [0] * (m + 1)
    tested = [d for d in range(m) if d not in skip]

    def admissible(path):
        j = len(path) - 1
        # Test intervals ending at j. In the display after omitting d,
        # every C before d and B after d is later in its column.
        for d in tested:
            if d == 0 or d >= j:
                continue
            left = 0
            for i in range(d - 1, -1, -1):
                left |= path[i][1]
                if not (left & path[j][1]):
                    continue
                right = 0
                for s in range(j, d, -1):
                    right |= path[s][0]
                    if (right & left) and (right & path[i][0]):
                        return False
        return True

    def search(path):
        j = len(path)
        counts[j] += 1
        if j == m:
            raise RuntimeError(("surviving assignment", path))
        for pair in choices[j]:
            q = path + [pair]
            if admissible(q):
                search(q)

    search([])
    print(m, skip, counts, flush=True)


if __name__ == "__main__":
    for m in (6, 7, 8):
        for skip in combinations(range(1, m - 1), m - 6):
            check(m, skip)
