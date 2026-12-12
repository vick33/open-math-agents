"""Finite premises for partial splits with at most three gaps."""

import argparse
from itertools import combinations_with_replacement
import time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from encoding import One, Split, Narrow


def low_ordinary(g, gaps):
    # At least one ordinary column has at most two gaps.
    low = []
    for i, gap in enumerate(gaps):
        selector = g.V.id(("low", i))
        low.append(selector)
        for row in CardEnc.atmost(
            gap, 2, vpool=g.V, encoding=EncType.seqcounter
        ).clauses:
            g.add(-selector, *row)
    g.add(*low)


def one_case(k, n, m1, m2, other_holes, low):
    g = One(m1, m2, k)
    g.potential(n, other_holes)
    if low:
        low_ordinary(
            g,
            [
                [g.conj(-g.members(i, r), -g.exclusions(i, r)) for r in range(n - 1)]
                for i in range(k - 1)
            ],
        )
    return g


def instances(family):
    if family == "controls":
        yield "grid-seven", one_case(7, 7, 4, 4, 2, False), True
        yield "grid-two-gaps", Split(7, 2, 7, False), True
        return
    if family in ("unique", "low"):
        for k in (8, 9) if family == "unique" else (6, 7):
            end = {6: 15, 7: 19, 8: 24, 9: 27}[k]
            for n in range(11, end + 1):
                for m2, m1 in combinations_with_replacement(range(2, 6), 2):
                    if m1 + m2 <= k:
                        continue
                    for ha in range(3):
                        yield (
                            (k, n, m1, m2, ha),
                            one_case(k, n, m1, m2, ha, k < 8),
                            False,
                        )
        return
    if family == "double":
        for n in (11, 12):
            yield (8, n), Split(8, 2, n), False
        for n in (11, 12, 13):
            yield (9, n), Narrow(9, 2, n).restrictions(), False
        return
    if family == "last":
        g = Split(7, 2, 11, False)
        low_ordinary(g, g.gap[:5])
        yield (7, 11), g, False
        return
    raise ValueError(family)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--solver", default="cadical195")
    p.add_argument("families", nargs="*")
    args = p.parse_args()
    for family in args.families or ["controls", "unique", "low", "double", "last"]:
        print("Begin", family, flush=True)
        start = time.time()
        count = 0
        for key, case, want in instances(family):
            with Solver(name=args.solver, bootstrap_with=case.cnf) as solver:
                result = solver.solve()
                print(key, len(case.cnf), "SAT" if result else "UNSAT", flush=True)
                if result != want:
                    raise ValueError((key, solver.get_model()))
                count += 1
        print("Done", family, count, round(time.time() - start, 2), flush=True)


if __name__ == "__main__":
    main()
