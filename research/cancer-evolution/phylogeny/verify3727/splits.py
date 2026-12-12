"""Partial split clauses adapted from the check for #3587.
Split also handles h=0 here. With order=False the ordinary columns
are not sorted by the designated orientation of the deletion witness.
"""

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool


def bits(mask):
    while mask:
        t = mask & -mask
        yield t.bit_length() - 1
        mask ^= t


class One:
    def __init__(self, m, n, k):
        # m and n include the unique exceptional column. Their union is k.
        self.V = IDPool()
        self.cnf = []
        self.true = self.V.id("true")
        self.add(self.true)
        self.t = t = k - 1
        self.a = a = t
        self.b = b = t + 1
        self.m = m
        self.n = n
        self.full = (1 << t) - 1
        self.P = [
            ((1 << (m - 1)) - 1) | (1 << a),
            (self.full ^ ((1 << (k - n)) - 1)) | (1 << b),
        ]
        self.common = self.P[0] & self.P[1]
        self.modes = []
        for i in range(t):
            if 1 << i & self.common:
                self.modes.append(self.V.id(("mode", i)))
            else:
                self.modes.append(self.true if 1 << i & self.P[0] else -self.true)
        self.connected = {}
        # A and B are the two possible away-from-root sides.
        for p in self.P:
            self.add(self.conn(p))
            for j in bits(p):
                self.add(*[self.d(j, w) for w in bits(p ^ (1 << j))])
        for s in range(1, self.full + 1):
            if s.bit_count() > 1:
                self.avoid(s, [-self.true])
            for side, p in enumerate(self.P):
                r = t + side
                M = s | (1 << r)
                if M == p:
                    continue
                # A smaller certificate disallows this as a displaying orientation after
                # any deletion preserving the first certificate.
                lic = [
                    (1 if side == 0 else -1) * self.modes[j]
                    for j in bits(self.full ^ s)
                ]
                if M & p == M:
                    self.avoid(M, [-self.true])
                elif lic and M.bit_count() <= 5:
                    self.avoid(M, [-z for z in lic])
        for side, p in enumerate(self.P):
            # In a proper connected subset of a minimal obstruction, each
            # extension by a neighbor adds at least one taxon.
            for s in range(1, p):
                if s & p != s or s.bit_count() < 2:
                    continue
                for v in bits(s):
                    if v >= t and s.bit_count() == 4:
                        self.add(
                            -self.conn(s), *[self.d(v, w) for w in bits(s ^ (1 << v))]
                        )

    def add(self, *lits):
        if not lits:
            raise ValueError
        self.cnf.append(list(lits))

    def conj(self, *ls):
        s = set(ls)
        if -self.true in s or any(-l in s for l in s):
            return -self.true
        s.discard(self.true)
        if not s:
            return self.true
        if len(s) == 1:
            return s.pop()
        k = ("and", *sorted(s))
        if k in self.V.obj2id:
            return self.V.id(k)
        v = self.V.id(k)
        for l in s:
            self.add(-v, l)
        self.add(v, *[-l for l in s])
        return v

    def disj(self, *ls):
        return -self.conj(*[-l for l in ls])

    def g(self, i, j):
        assert i != j
        return self.V.id(("g", min(i, j), max(i, j)))

    def d(self, i, j):
        assert i != j
        if i >= self.t:
            return self.g(i ^ self.a ^ self.b, j)
        return self.V.id(("d", i, j))

    def conn(self, s):
        if s.bit_count() == 1:
            return self.true
        if s not in self.connected:
            options = []
            for j in bits(s & (s - 1)):
                rest = s ^ (1 << j)
                z = self.disj(*[self.g(j, w) for w in bits(rest)])
                options.append(self.conj(z, self.conn(rest)))
            self.connected[s] = self.disj(*options)
        return self.connected[s]

    def avoid(self, s, conditions):
        sinks = []
        for j in bits(s):
            sinks.append(self.conj(*[-self.d(j, w) for w in bits(s ^ (1 << j))]))
        for c in conditions:
            self.add(c, -self.conn(s), *sinks)

    def members(self, i, r):
        return self.V.id(("L", i, r))

    def exclusions(self, i, r):
        if i >= self.t:
            return self.members(i ^ self.a ^ self.b, r)
        return self.V.id(("R", i, r))

    def potential(self, N, ha=2):
        # N includes root. First ha rows are pivot holes. Other rows are A or B.
        t = self.t
        a = self.a
        b = self.b
        rng = range(N - 1)
        L, R = self.members, self.exclusions
        for r in rng:
            if r < ha:
                self.add(-L(a, r))
                self.add(-L(b, r))
            else:
                self.add(L(a, r), L(b, r))
                self.add(-L(a, r), -L(b, r))
                if r > ha:
                    self.add(L(a, r - 1), -L(a, r))
        self.add(L(a, ha + 1))
        self.add(L(b, N - 3))
        for i in range(t):
            gap = []
            for r in rng:
                self.add(-L(i, r), -R(i, r))
                gap.append(self.conj(-L(i, r), -R(i, r)))
            self.cnf.extend(
                CardEnc.atmost(
                    gap, 3, vpool=self.V, encoding=EncType.seqcounter
                ).clauses
            )
            self.cnf.extend(
                CardEnc.atleast(
                    [L(i, r) for r in rng], 2, vpool=self.V, encoding=EncType.seqcounter
                ).clauses
            )
            self.add(*[R(i, r) for r in rng])
            for j in range(t + 2):
                if j == i:
                    continue
                for op, key in ((L, self.g), (R, self.d)):
                    if op == L and j < i:
                        continue
                    val = self.disj(*[self.conj(op(i, r), L(j, r)) for r in rng])
                    self.add(-key(i, j), val)
                    self.add(key(i, j), -val)
        # Canonical ordering of rows within fixed pivotal class.
        for r in range(N - 2):
            if r + 1 == ha:
                continue
            same = self.true if r + 1 < ha else self.disj(-L(a, r), L(a, r + 1))
            for i in range(t):
                for op in (L, R):
                    x, y = op(i, r), op(i, r + 1)
                    self.add(-same, x, -y)
                    same = self.conj(same, self.disj(-x, y))


class Split(One):
    def __init__(self, k, h, N, alpha=True, sort=True, order=True):
        t = self.t = k - h
        self.k = k
        self.h = h
        self.N = N
        self.V = IDPool()
        self.cnf = []
        self.connected = {}
        self.true = self.V.id("true")
        self.add(self.true)
        self.full = (1 << k) - 1
        self.level = set(range(1 << h))
        L, R = self.members, self.exclusions
        gap = self.gap = []
        for i in range(k):
            a = []
            for r in range(N - 1):
                self.add(-L(i, r), -R(i, r))
                a.append(self.conj(-L(i, r), -R(i, r)))
            gap.append(a)
            self.atmost(a, 3 - (i >= t))
            self.atleast([L(i, r) for r in range(N - 1)], 2)
            self.atleast([R(i, r) for r in range(N - 1)], 1 + (i >= t))
        if alpha:
            for r in range(N - 1):
                self.atleast([gap[i][r] for i in range(k)], h)
        for i in range(k + h):
            for j in range(k + h):
                if i == j or self.flip(i) == j:
                    continue
                for op, key in ((L, self.g), (R, self.d)):
                    if op == L and j < i or op == R and i >= t:
                        continue
                    val = self.disj(
                        *[self.conj(op(i, r), L(j, r)) for r in range(N - 1)]
                    )
                    self.add(-key(i, j), val)
                    self.add(key(i, j), -val)
        # Rows are lexicographically decreasing by states, special columns first
        for r in range(N - 2):
            self.lex(
                [op(i, r) for i in [*range(t, k), *range(t)] for op in (L, R)],
                [op(i, r + 1) for i in [*range(t, k), *range(t)] for op in (L, R)],
            )
        # Select one displaying orientation for each omission.
        self.mode = [{} for _ in range(k)]
        for i in range(k):
            for a in sorted(self.level):
                if i >= t:
                    if h <= 2 and (a & ~(1 << (i - t))):
                        self.mode[i][a] = -self.true
                    elif a & (1 << (i - t)):
                        self.mode[i][a] = self.mode[i][a ^ (1 << (i - t))]
                    else:
                        self.mode[i][a] = self.V.id(("mode", i, a))
                else:
                    self.mode[i][a] = self.V.id(("mode", i, a))
            use = list(set(self.mode[i].values()) - {-self.true})
            self.add(*use)
            self.atmost(use, 1)
        # Ordinary columns in order of the designated deletion witness.
        for i in range(t - 1):
            for a in sorted(self.level):
                for b in range(a if order else 0):
                    self.add(-self.mode[i][a], -self.mode[i + 1][b])
                if sort:
                    self.lex(
                        [op(i, r) for r in range(N - 1) for op in (L, R)],
                        [op(i + 1, r) for r in range(N - 1) for op in (L, R)],
                        self.conj(self.mode[i][a], self.mode[i + 1][a]),
                    )
        if h == 2:
            # The two special columns may be exchanged, making count(01) >= count(10).
            self.atleast(
                [self.mode[i][1] for i in range(t)]
                + [-self.mode[i][2] for i in range(t)],
                t,
            )
        self.certs = {}
        for a in sorted(self.level):
            ob = []
            for s in range(1, 1 << k):
                if s.bit_count() < 2 or s.bit_count() > 5:
                    continue
                if a and s < (1 << t):
                    continue
                key = s ^ ((a << t) & s) ^ (((a << t) & s) << h)
                if key not in self.certs:
                    self.certs[key] = self.conj(
                        self.conn(key),
                        *[
                            self.disj(*[self.d(v, w) for w in bits(key ^ (1 << v))])
                            for v in bits(key)
                        ],
                    )
                bad = self.certs[key]
                if h and s < (1 << t):
                    self.add(-bad)
                    continue
                ob.append((s, bad))
                for v in bits(self.full ^ s):
                    self.add(-bad, -self.mode[v][a])
            self.add(*[b for s, b in ob])

    def atmost(self, A, c):
        if c < len(A):
            self.cnf.extend(
                CardEnc.atmost(A, c, vpool=self.V, encoding=EncType.seqcounter).clauses
            )

    def atleast(self, A, c):
        if c > 0:
            self.cnf.extend(
                CardEnc.atleast(A, c, vpool=self.V, encoding=EncType.seqcounter).clauses
            )

    def lex(self, X, Y, same=None):
        if same is None:
            same = self.true
        for x, y in zip(X, Y):
            self.add(-same, x, -y)
            same = self.conj(same, self.disj(-x, y))

    def flip(self, i):
        if i < self.t:
            return None
        return i + self.h if i < self.k else i - self.h

    def d(self, i, j):
        if i >= self.t:
            return self.g(self.flip(i), j)
        return self.V.id(("d", i, j))

    def members(self, i, r):
        if i >= self.k:
            return self.exclusions(i - self.h, r)
        return self.V.id(("L", i, r))

    def exclusions(self, i, r):
        return self.V.id(("R", i, r))
