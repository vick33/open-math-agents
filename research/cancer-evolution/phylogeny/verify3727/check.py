"""Run the finite SAT tests for the one-three-block reduction."""

import argparse
from itertools import combinations_with_replacement
from time import monotonic

from median import Terminal, audit, build, critical, endpoints
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from splits import One, Split

from unique import Sensitive, Sole, Twin, deeper, distinct, groups, low


def ten():
    for m, n in combinations_with_replacement(range(2, 6), 2):
        if m + n < 8:
            continue
        for g in (0, 1):
            q = One(n, m, 7)
            q.potential(10, g)
            yield ("binary-special", m, n, g), q, False
    # If all seven are partial splits, h>=2 needs exactly one low column,
    # and some degree-two row with the low column ordinary.
    q = Split(7, 2, 10, True)
    w = []
    for i in range(5):
        v = q.V.id(("low", i))
        w.append(v)
        for cl in CardEnc.atmost(
            q.gap[i], 2, vpool=q.V, encoding=EncType.seqcounter
        ).clauses:
            q.add(-v, *cl)
    q.add(*w)
    yield ("binary-double",), q, False
    for o in combinations_with_replacement(range(5), 3):
        if sum(o) == 6:
            G = deeper(distinct(low(Sole(7, 3, 10, o))), o)
            yield ("T", o), G, False
    for w in (0, 1):
        for o in groups(7, w):
            q = Sensitive(7, 10, o) if w else Twin(7, 10, o, 0)
            yield ("J", w, o), distinct(low(q)), False


def partial():
    for k in (7, 6):
        for N in range(5 if k == 7 else 11, 30):
            for m, n in combinations_with_replacement(range(2, 6), 2):
                if m + n < k + 1:
                    continue
                for gaps in range(3):
                    G = One(n, m, k)
                    G.potential(N, gaps)
                    if k == 7 and gaps < 2 and 11 <= N <= 20:
                        yield ("special", k, N, n, m, gaps), G, False
                        G = One(n, m, k)
                        G.potential(N, gaps)
                    indicators = []
                    for i in range(k - 1):
                        h = [
                            G.conj(-G.members(i, r), -G.exclusions(i, r))
                            for r in range(N - 1)
                        ]
                        a = G.V.id(("low", i))
                        indicators.append(a)
                        for c in CardEnc.atmost(
                            h, 2, vpool=G.V, encoding=EncType.seqcounter
                        ).clauses:
                            G.add(-a, *c)
                    G.add(*indicators)
                    yield ("ordinary", k, N, n, m, gaps), G, False


def unique_j(which):
    for k in (7, 8, 9):
        for N in range(11, 3 * k - int(k == 7)):
            for o in groups(k, which):
                if which == 1 and o[1] + o[2] == 4 and N > 19:
                    continue
                G = Sensitive(k, N, o) if which else Twin(k, N, o, 0)
                if k == 7:
                    low(G)
                distinct(G)
                yield ("J", which, k, N, o), G, False


def unique_t():
    for k in (7, 8, 9):
        last = 19 if k == 7 else (3 * (k - 1) + 4) // 2
        for N in range(11, last + 1):
            for o in combinations_with_replacement(range(5), 3):
                if sum(o) != k - 1:
                    continue
                G = Sole(k, 3, N, o, int(k > 7))
                if k == 7:
                    low(G)
                deeper(distinct(G), o)
                yield ("T", k, N, o), G, False


def joint():
    G, _ = audit(0, 2)
    yield ("covered", 11), G, False
    for total in range(4, 10):
        for a in range(2, total // 2 + 1):
            b = total - a
            for h in range(3):
                yield (
                    ("endpoints", a, b, h),
                    endpoints(5, a, b, h),
                    (a, b, h) == (2, 2, 2),
                )


def individual():
    for n in range(11, 14):
        for a in (0, 1):
            yield ("covered", n, a), Terminal(n, 1, 2, a), False
        yield ("root in A", n), Terminal(n, 0, 2, 1), False
        yield ("large away", n), build(n, 26 - 2 * n, 3), False
        G = build(n, 26 - 2 * n, 2)
        G.atmost([G.members(0, r) for r in range(n - 1)], 2)
        G.atmost([G.V.id(("bc", 10, r)) for r in range(n - 1)], 1)
        yield ("small root class", n), G, False
    for which in (0, 1):
        G = build(11, 1, 2)
        for r in range(10):
            for j in range(1, 5):
                G.add(-G.V.id(("bc", 10, r)), -G.members(j, r))
        if which == 0:
            G.atleast([G.V.id(("bc", 12, r)) for r in range(10)], 4)
        else:
            G.atmost([G.conj(*[-g[r] for g in G.gap]) for r in range(10)], 0)
        yield ("large Y" if which == 0 else "one root", 11), G, False
    yield ("essential leaves", 11), critical(), False


if __name__ == "__main__":
    cases = {
        "partial": partial,
        "ten": ten,
        "joint": joint,
        "individual": individual,
        "two": lambda: unique_j(0),
        "one": lambda: unique_j(1),
        "ternary": unique_t,
    }
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--solver", default="cadical195")
    ap.add_argument("names", nargs="*", help=", ".join(cases))
    args = ap.parse_args()
    for family in args.names or cases:
        count = positive = 0
        st = monotonic()
        for name, G, want in cases[family]():
            with Solver(name=args.solver, bootstrap_with=G.cnf) as S:
                got = S.solve()
            print(
                family,
                name,
                "SAT" if got else "UNSAT",
                round(monotonic() - st, 2),
                flush=True,
            )
            if want != got:
                raise ValueError((name, want, got))
            count += 1
            positive += int(got)
        print("PASS", family, count, positive, "positive", flush=True)
