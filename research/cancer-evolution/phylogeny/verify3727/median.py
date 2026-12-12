"""Median tests. Terminal uses the first column as an individual test.
Linked uses the first two columns as the two splits of a joint test.
"""

from functools import lru_cache
from itertools import combinations, product

from pysat.card import CardEnc, EncType
from splits import Split


class Terminal(Split):
    def __init__(self, N, h, cap=2, acase=0):
        # Use h=1 only when every taxon has a gap and x has gap in last binary.
        super().__init__(5, h, N, False, False)
        V = self.V
        L = self.members
        R = self.exclusions
        self.atmost(self.gap[0], 2)
        if h:
            for r in range(N - 1):
                self.add(*[g[r] for g in self.gap])
        for i in range(1, 4 - h):
            for a in range(1 << h):
                self.lex(
                    [op(i, r) for r in range(N - 1) for op in (L, R)],
                    [op(i + 1, r) for r in range(N - 1) for op in (L, R)],
                    self.conj(self.mode[i][a], self.mode[i + 1][a]),
                )
        # Refine the BC side into two nonsingleton classes. Check B|AC and C|AB
        # together with the four other splits (before any merger).
        w = [(2 * i, 2 * i + 1) for i in range(5)] + [(10, 11), (12, 13)]

        def member(i, r):
            if i < 10:
                if r < 0:
                    return self.true if i % 2 and i // 2 < 5 - h else -self.true
                return (R if i % 2 else L)(i // 2, r)
            if r < 0:
                return (
                    self.true
                    if (i % 2 == 0 and i == 10 and acase == 0)
                    or (i % 2 == 1 and (i == 13 or acase == 1))
                    else -self.true
                )
            if i % 2 == 0:
                return V.id(("bc", i, r))
            return self.disj(
                member(0 if not acase else 1, r), member(12 if i == 11 else 10, r)
            )

        for r in range(N - 1):
            B, C = member(10, r), member(12, r)
            z = member(1 - acase, r)
            self.add(-z, B, C)
            self.add(-B, z)
            self.add(-C, z)
            self.add(-B, -C)
        for i in (10, 12):
            self.atleast([member(i, r) for r in range(-1, N - 1)], 2)
        self.atleast([member(i, r) for i in (0, 1) for r in range(-1, N - 1)], N - 2)

        @lru_cache(None)
        def meet(v, u):
            if v // 2 == u // 2:
                return -self.true
            if v > u:
                return meet(u, v)
            return self.disj(
                *[self.conj(member(v, r), member(u, r)) for r in range(-1, N - 1)]
            )

        @lru_cache(None)
        def linked(P):
            if len(P) == 1:
                return self.true
            return self.disj(
                *[
                    self.conj(
                        linked(P[:i] + P[i + 1 :]),
                        self.disj(*[meet(z, P[i]) for z in P if z != P[i]]),
                    )
                    for i in range(1, len(P))
                ]
            )

        def bad(P):
            P = tuple(P)
            return self.conj(
                linked(P),
                *[self.disj(*[meet(v ^ 1, u) for u in P if u != v]) for v in P],
            )

        def rooted(special):
            left = [2, 4, 6, special, 10 + int(not acase), 12]
            return self.conj(
                *[-bad(p) for count in range(2, 6) for p in combinations(left, count)]
            )

        self.add(rooted(8), rooted(9) if h else -self.true)
        if cap >= 2:
            # No binary gap assignment can produce a smaller obstruction of at most cap columns.
            for count in range(2, cap + 1):
                for I in combinations(range(1, 5), count):
                    for P in product(*(w[i] for i in I)):
                        z = bad(P)
                        for v in P:
                            for r in range(-1, N - 1):
                                gate = (
                                    self.gap[v // 2][r]
                                    if r >= 0
                                    else self.true
                                    if v // 2 == 4 and h
                                    else -self.true
                                )
                                self.add(
                                    -z, -gate, *[-member(u ^ 1, r) for u in P if u != v]
                                )
            for v in range(2, 10):
                for b in (acase, 10, 12):
                    for c in (acase, 10, 12):
                        if c == b:
                            continue
                        for r in range(-1, N - 1):
                            gate = (
                                self.gap[v // 2][r]
                                if r >= 0
                                else self.true
                                if v // 2 == 4 and h
                                else -self.true
                            )
                            self.add(
                                -gate,
                                -member(b, r),
                                -meet(v, b),
                                -meet(v, c),
                                -meet(v ^ 1, c),
                            )


class Linked(Split):
    def __init__(self, n, h=0, k=5, med=0):
        super().__init__(k, h, n, False, False, False)
        # h=0 and no symmetry of columns allowed. h=1 outgroup gap last.
        # Use two low columns at 0 and 1. Outgroup in middle or below side.
        L, R = self.members, self.exclusions
        for r in range(n - 1):
            self.add(-self.gap[0][r], self.gap[1][r])
            self.add(-self.gap[1][r], self.gap[0][r])
            self.add(-L(1, r), -L(0, r) if not med else L(0, r))
        self.atmost(self.gap[0], 2)
        self.atleast(
            [self.conj((L if med else R)(0, r), R(1, r)) for r in range(n - 1)], 1 + med
        )
        for r in range(n - 1):
            # Taxa at an endpoint must have a gap among other columns
            if k == 5 and h == 0:
                self.add(
                    -L(0, r) if not med else -R(0, r),
                    *[self.gap[i][r] for i in range(2, k)],
                )
                self.add(-L(1, r), *[self.gap[i][r] for i in range(2, k)])
        for i in range(2, k - 1 - h):
            self.lex(
                [op(i, r) for r in range(n - 1) for op in (L, R)],
                [op(i + 1, r) for r in range(n - 1) for op in (L, R)],
            )


def audit(med, cap):
    G = Linked(11, 1, 5, med)
    for r in range(10):
        G.add(*[g[r] for g in G.gap])

    def get(v, r):
        j = v // 2
        if r < 0:
            return G.true if v % 2 and j < 4 else -G.true
        return (G.members if v % 2 == 0 else G.exclusions)(j, r)

    @lru_cache(None)
    def W(v, r):
        if v >= 0:
            return get(v, r)
        if v == -1:
            return G.conj(get(0 if med else 1, r), get(3, r))  # central T state
        return G.disj(get(1 if med else 0, r), get(2, r))

    @lru_cache(None)
    def meet(u, v):
        if u == v:
            return G.true
        if u > v:
            return meet(v, u)
        return G.disj(*[G.conj(W(u, r), W(v, r)) for r in range(-1, 10)])

    def bad(P):
        @lru_cache(None)
        def linked(U):
            if len(U) == 1:
                return G.true
            return G.disj(
                *[
                    G.conj(
                        linked(U[:i] + U[i + 1 :]),
                        G.disj(*[meet(z, U[i]) for z in U if z != U[i]]),
                    )
                    for i in range(1, len(U))
                ]
            )

        return G.conj(
            linked(P), *[G.disj(*[meet(v ^ 1, u) for u in P if u != v]) for v in P]
        )

    # At x the original pair forces median Z to be impossible. Require
    # at least one of the two other medians. Any feasible root orientation may be used.
    def works(endpoint, last):
        p = [endpoint, -2 if not med else -1, 4, 6, last]
        return G.conj(*[-bad(z) for m in range(2, 6) for z in combinations(p, m)])

    Q = [G.disj(works(i, 8), works(i, 9)) for i in [0, 2]]
    G.add(*Q)
    for h in range(2, cap + 1):
        for I in combinations([2, 3, 4], h):
            for P in product(*[(2 * i, 2 * i + 1) for i in I]):
                z = bad(P)
                for v in P:
                    for r in range(-1, 10):
                        g = (
                            G.gap[v // 2][r]
                            if r >= 0
                            else G.true
                            if v >= 8
                            else -G.true
                        )
                        G.add(-z, -g, *[-W(u ^ 1, r) for u in P if u != v])
    ts = (med, 2, -1)
    for v in range(4, 10):
        for a in ts:
            for b in ts:
                if a == b:
                    continue
                for r in range(-1, 10):
                    g = G.gap[v // 2][r] if r >= 0 else G.true if v >= 8 else -G.true
                    G.add(-g, -W(a, r), -meet(v, a), -meet(v, b), -meet(v ^ 1, b))
    return G, Q


def critical(minrows=2, many=4):
    G = Split(4, 0, 11, False, False)
    G.atmost(G.gap[0], 2)
    for i in range(1, 3):
        G.lex(
            [op(i, r) for r in range(10) for op in (G.members, G.exclusions)],
            [op(i + 1, r) for r in range(10) for op in (G.members, G.exclusions)],
        )
    # All unmasked root-class rows for the first conflict must be
    # individually necessary for the second (delete one; another can anchor
    # the first). They have at most one ordinary observation in this test.
    for side in (G.members, G.exclusions):
        necessary = []
        extra = []
        for y in range(10):

            def meet(i, j, op=G.members, y=y):
                return G.disj(
                    *[G.conj(op(i, r), G.members(j, r)) for r in range(10) if r != y]
                )

            def conn(P):
                if len(P) == 1:
                    return G.true
                return G.disj(
                    *[
                        G.conj(
                            conn(P[:i] + P[i + 1 :]),
                            G.disj(*[meet(v, P[i]) for v in P if v != P[i]]),
                        )
                        for i in range(1, len(P))
                    ]
                )

            bad = G.conj(
                conn(list(range(4))),
                *[
                    G.disj(*[meet(v, u, G.exclusions) for u in range(4) if u != v])
                    for v in range(4)
                ],
            )
            gap = G.disj(
                *[
                    G.conj(G.gap[i][y], G.gap[j][y])
                    for i, j in combinations(range(1, 4), 2)
                ]
            )
            necessary.append(G.conj(gap, side(0, y), -bad))
            extra.append(G.conj(side(0, y), -bad))

        if side == G.members:
            one = necessary, extra
        else:
            two = necessary, extra
    q = G.V.id("side")
    for gate, (poss, extra) in [(q, one), (-q, two)]:
        for cl in CardEnc.atleast(
            extra, many, vpool=G.V, encoding=EncType.seqcounter
        ).clauses:
            G.add(-gate, *cl)
        for cl in CardEnc.atleast(
            poss, minrows, vpool=G.V, encoding=EncType.seqcounter
        ).clauses:
            G.add(-gate, *cl)
    return G


def build(n, extra_limit=1, sz=2):
    G = Terminal(n, 0, 2, 0)
    L = G.members
    extra = []
    for r in range(n - 1):
        for i in range(2, 5):
            extra.append(
                G.conj(
                    G.gap[i][r],
                    G.disj(
                        *[
                            G.conj(G.gap[j][r], G.gap[z][r])
                            for j in range(i)
                            for z in range(j)
                        ]
                    ),
                )
            )
    G.atmost(extra, extra_limit)
    G.atleast([L(0, r) for r in range(n - 1)], sz)
    return G


class Avoid(Linked):
    def __init__(self, n, k=5):
        super().__init__(n, k=k)
        L, R = self.members, self.exclusions
        for r in range(n - 1):
            for i in range(2, k):
                self.add(-R(0, r), -R(1, r), -L(i, r))


def endpoints(k, a, b, h):
    N = a + b + h + 2
    G = Avoid(N, k)
    L, R = G.members, G.exclusions
    # Keep x and one duplicate in the middle class.
    for r in range(N - 1):
        if r < a:
            G.add(L(0, r))
        elif r < a + b:
            G.add(L(1, r))
        elif r == a + b:
            G.add(R(0, r))
            G.add(R(1, r))
        else:
            G.add(G.gap[0][r])
    for r in range(a + b):
        G.add(*[G.gap[i][r] for i in range(2, k)])

    return G
