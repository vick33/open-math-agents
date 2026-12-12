"""Unique-gap tests for one three-block column."""

from itertools import combinations, permutations

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from splits import Split


def profiles(k, t, bin_gap, extra_gaps):
    return (
        [(2, 0)] * (k - len(t) - bin_gap)
        + [(2, 1)] * bin_gap
        + list(zip(t, extra_gaps))
    )


class Mixed(Split):
    def g(self, i, j):
        if self.col[i] == self.col[j]:
            return -self.true
        return self.V.id(("g", min(i, j), max(i, j)))

    def L(self, v, r):
        if r == -1:
            i = self.col[v]
            return (
                self.true if not self.prof[i][1] and v == self.w[i][0] else -self.true
            )
        return self.V.id(("L", v, r))


class Twin(Mixed):
    def __init__(self, k, N, U, which, limit=True):
        # Last two columns are binary unknown and ternary anchored.
        # U = counts in ordinary deletions choosing 0,1B,1C.
        self.k = k
        self.t = t = k - 2
        self.N = N
        self.prof = prof = profiles(k, [3], 1, [0])
        self.V = IDPool()
        self.cnf = []
        self.connected = {}
        self.true = self.V.id("true")
        self.add(self.true)
        col = self.col = []
        self.w = []
        for i, (d, b) in enumerate(prof):
            self.w.append(list(range(len(col), len(col) + d)))
            col.extend([i] * d)
        L = self.L
        gap = self.gap = []
        for i, (d, b) in enumerate(prof):
            w = self.w[i]
            g = []
            for r in range(N - 1):
                row = [L(v, r) for v in w]
                self.atmost(row, 1)
                g.append(self.conj(*[-a for a in row]))
            gap.append(g)
            self.atmost(g, 5 - d - b)
            for j, v in enumerate(w):
                self.atleast([L(v, r) for r in range(N - 1)], 2 - int(not b and not j))
        for r in range(N - 1):
            self.add(*[gap[i][r] for i in range(k)])
        for i in range(len(col)):
            for j in range(i):
                if col[i] == col[j]:
                    continue
                val = self.disj(
                    *[self.conj(L(i, r), L(j, r)) for r in range(-1, N - 1)]
                )
                self.add(-self.g(i, j), val)
                self.add(self.g(i, j), -val)
        A = [t, k - 1, *range(t)]
        for r in range(N - 2):
            self.lex(
                [L(v, r) for i in A for v in self.w[i]],
                [L(v, r + 1) for i in A for v in self.w[i]],
            )
        assign = [j for j, count in enumerate(U) for _ in range(count)]
        assert len(assign) == t
        for i in range(t - 1):
            if assign[i] == assign[i + 1]:
                self.lex(
                    [L(v, r) for r in range(N - 1) for v in self.w[i]],
                    [L(v, r) for r in range(N - 1) for v in self.w[i + 1]],
                )
        if limit:
            for i, (d, b) in enumerate(prof):
                for v in self.w[i]:
                    for r in range(-1, N - 1):
                        if r < 0 and not b:
                            continue
                        gate = gap[i][r] if r >= 0 else self.true
                        reject = [
                            self.conj(L(u, r), -self.g(u, v))
                            for u in range(len(col))
                            if col[u] != i
                        ]
                        self.add(-gate, *reject)
        _a, b, c = self.w[k - 1]
        _z0, z1 = self.w[t]
        left = [w[1] for w in self.w[:t]]

        def conflict(cliques, side, deep=None):
            links = self.conn(sum(1 << x for x in cliques))
            outgoing = []
            for v in cliques:
                prior = self.w[col[v]][0] if col[v] != t else self.w[t][1 - side]
                out = [self.g(w, prior) for w in cliques if w != v]
                if deep is not None and col[v] == k - 1:
                    out.extend(self.g(w, deep) for w in cliques if w != v)
                outgoing.append(self.disj(*out))
            return self.conj(links, *outgoing)

        for r in range(2, 6):
            for S in combinations(left + [b, c], r):
                self.add(-conflict(S, 0))
        for h in range(2):
            need = [left[i] for i, o in enumerate(assign) if bool(o) == bool(h)]
            admit = []
            for r in range(1, 5):
                for P in combinations(left + [b, c], r):
                    z = conflict((*P, self.w[t][h]), h)
                    if (
                        (which == 1 and h == 1)
                        or any(v not in P for v in need)
                        or (h == 0 and which == 0 and (b not in P and c not in P))
                    ):
                        self.add(-z)
                    else:
                        admit.append(z)
            if not (which == 1 and h == 1):
                self.add(*admit)
        if which == 1:
            # Both deeper possibilities fail, and all active left sets in each
            # minimal failing subsystem must avoid the root class A.

            for i, (first, last) in enumerate([(b, c), (c, b)]):
                need = [left[j] for j, o in enumerate(assign) if o == 1 + i]
                if i == 0:
                    need.append(z1)
                witnesses = []
                for r in range(1, 5):
                    for P in combinations(left + [z1], r):
                        z = conflict((*P, last), 1, first)
                        if any(v not in P for v in need):
                            self.add(-z)
                        else:
                            witnesses.append(z)
                self.add(*witnesses)
        else:
            # Sort the two unconstrained non-root mixed states by cardinality only.
            self.atleast(
                [L(b, r) for r in range(N - 1)] + [-L(c, r) for r in range(N - 1)],
                N - 1,
            )


def groups(k, which):
    if which == 0:
        for p in range(4):
            if k - 2 - p <= 4:
                yield (p, k - 2 - p, 0)
    else:
        for p in range(5):
            for u in range(4):
                v = k - 2 - p - u
                if v >= 0 and v <= 4 and u + v <= 4:
                    yield (p, u, v)


class Sensitive(Twin):
    def __init__(self, k, N, U):
        super().__init__(k, N, U, 1)
        t = self.t
        L = self.L
        z0, z1 = self.w[t]
        a, b, c = self.w[-1]
        self.add(-self.g(z1, a))
        self.atmost([L(a, r) for r in range(N - 1)], 9)
        if U[1] + U[2] == 4:
            self.atleast([L(a, r) for r in range(N - 1)], N - 10)
        left = [w[1] for w in self.w[:t]]
        # Quantify deletion of every potentially essential taxon of A. Both
        # deeper conflicts survive this deletion under orientation 1.
        for r in range(min(9, N - 1)):
            mark = L(a, r)
            active = left + [z0, b, c]

            def rank(i, j, r=r):
                return (
                    self.V.id(("rank", r, i, j))
                    if i < j
                    else -self.V.id(("rank", r, j, i))
                )

            def live(i, j, r=r):
                return self.V.id(("reach", r, i, j)) if i != j else self.true

            def meet(i, j, r=r):
                if self.col[i] == self.col[j]:
                    return -self.true
                return self.disj(
                    *[self.conj(L(i, q), L(j, q)) for q in range(N - 1) if q != r]
                )

            for i, j, z in permutations(active, 3):
                self.add(-rank(i, j), -rank(j, z), rank(i, z))
            for i in active:
                opp = z1 if i == z0 else self.w[self.col[i]][0]
                for j in active:
                    if j == i:
                        continue
                    self.add(-mark, -live(i, j), -meet(opp, j))
                    adj = meet(i, j)
                    self.add(-mark, -rank(i, j), -adj, live(i, j))
                    for v in active:
                        if v in (i, j):
                            continue
                        self.add(
                            -mark, -live(i, v), -rank(i, j), -meet(v, j), live(i, j)
                        )


class Sole(Mixed):
    def __init__(self, k, m, N, orient, deficit=0, prescribe=True):
        t = self.t = k - 1
        self.k = k
        self.h = 1
        self.N = N
        self.prof = prof = [(2, 0)] * t + [(m, 1)]
        self.V = IDPool()
        self.cnf = []
        self.connected = {}
        self.true = self.V.id("true")
        self.add(self.true)
        col = self.col = []
        self.w = []
        for i, (d, b) in enumerate(prof):
            self.w.append(list(range(len(col), len(col) + d)))
            col.extend([i] * d)
        L = self.L
        self.gap = gap = []
        for i, (d, b) in enumerate(prof):
            w = self.w[i]
            g = []
            for r in range(N - 1):
                row = [L(v, r) for v in w]
                self.atmost(row, 1)
                g.append(self.conj(*[-a for a in row]))
            gap.append(g)
            self.atmost(g, 5 - d - b)
            for j, v in enumerate(w):
                self.atleast([L(v, r) for r in range(N - 1)], 2 - int(not b and not j))
        for r in range(N - 1):
            self.add(*[gap[i][r] for i in range(k)])
            if deficit:
                # Require two ordinary gap occurrences at taxa outside the mixed gaps.
                for i in range(t):
                    self.add(gap[t][r], *[gap[j][r] for j in range(t) if j != i])
        for i in range(len(col)):
            for j in range(i):
                if col[i] == col[j]:
                    continue
                val = self.disj(
                    *[self.conj(L(i, r), L(j, r)) for r in range(-1, N - 1)]
                )
                self.add(-self.g(i, j), val)
                self.add(self.g(i, j), -val)
        A = [t, *range(t)]
        for r in range(N - 2):
            self.lex(
                [L(v, r) for i in A for v in self.w[i]],
                [L(v, r + 1) for i in A for v in self.w[i]],
            )
        assign = [j for j, count in enumerate(orient) for _ in range(count)]
        assert len(assign) == t
        for i in range(t - 1):
            if assign[i] == assign[i + 1]:
                self.lex(
                    [L(v, r) for r in range(N - 1) for v in self.w[i]],
                    [L(v, r) for r in range(N - 1) for v in self.w[i + 1]],
                )
        special = self.w[t]
        left = [w[1] for w in self.w[:t]]

        def obstruct(cliques, first):
            links = self.conn(sum(1 << x for x in cliques))
            outgoing = []
            for v in cliques:
                prior = first if col[v] == t else self.w[col[v]][0]
                outgoing.append(
                    self.disj(*[self.g(w, prior) for w in cliques if w != v])
                )
            return self.conj(links, *outgoing)

        for r in range(2, 6):
            for S in combinations(left, r):
                self.add(-obstruct(S, None))
        for a, first in enumerate(special):
            required = [i for i, b in enumerate(assign) if b == a]
            witnesses = []
            for r in range(2, 6):
                for S in combinations(left + [v for v in special if v != first], r):
                    if not any(v in special for v in S) or not any(
                        v in left for v in S
                    ):
                        continue
                    z = obstruct(S, first)
                    if all(left[i] in S for i in required):
                        witnesses.append(z)
                    else:
                        self.add(-z)
            self.add(*witnesses)
        # Arity minimality at gaps requires a blocker of every merger.
        for i, (d, b) in enumerate(prof):
            for v in self.w[i]:
                for r in range(-1, N - 1):
                    if r < 0 and not b:
                        continue
                    gate = gap[i][r] if r >= 0 else self.true
                    reject = [
                        self.conj(L(u, r), -self.g(u, v))
                        for u in range(len(col))
                        if col[u] != i
                    ]
                    self.add(-gate, *reject)


def deeper(G, o):
    left = [w[1] for w in G.w[:-1]]
    assign = [j for j, count in enumerate(o) for _ in range(count)]
    for a, first in enumerate(G.w[-1]):
        possible = [j for j, h in enumerate(assign) if h == a]
        if not possible:
            continue
        U, V = [v for v in G.w[-1] if v != first]
        mode = [G.V.id(("second", j)) for j in possible]
        for second, last in ((U, V), (V, U)):
            for m in range(1, 5):
                for P in combinations(left, m):
                    T = (*P, last)
                    out = [
                        G.disj(*[G.g(G.w[G.col[v]][0], w) for w in T if w != v])
                        for v in P
                    ]
                    out.append(G.disj(*[G.g(second, w) for w in P]))
                    bad = G.conj(G.conn(sum(1 << x for x in T)), *out)
                    for j, z in zip(possible, mode):
                        if left[j] not in T:
                            G.add(-bad, z if last == U else -z)
    return G


def distinct(G):
    for x in range(-1, G.N - 1):
        for y in range(-1, G.N - 1):
            if x == y:
                continue
            G.add(*[G.conj(G.L(v, x), -G.L(v, y)) for w in G.w for v in w])
    return G


def low(G):
    low = []
    for i, (d, b) in enumerate(G.prof):
        a = G.V.id(("low", i))
        low.append(a)
        for cl in CardEnc.atmost(
            G.gap[i], 4 - d - b, vpool=G.V, encoding=EncType.seqcounter
        ).clauses:
            G.add(-a, *cl)
    G.add(*low)
    return G
