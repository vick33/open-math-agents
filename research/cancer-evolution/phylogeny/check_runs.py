"""Audit the finite cases from the directory containing the replay logs."""

import sys
import json
from pathlib import Path
from collections import Counter
from audit import check_projection, lower_counts
from shapes import write_shapes
from math import prod, factorial

if not __debug__:
    raise RuntimeError("Enable assertions")
if "--shapes" in sys.argv:
    for n in (6, 9, 10, 12):
        directory = Path(str(n))
        directory.mkdir(exist_ok=True)
        shapes = write_shapes(n, directory)
        assert sum(factorial(n) // order for _, order in shapes) == prod(
            range(1, 2 * n - 4, 2)
        )
        print(n, len(shapes))
    sys.exit()

regular = "--full" in sys.argv
if regular:
    reference = json.loads(Path("results.json").read_text())["12"]["shapes"]
    expected = {(12, "shape-" + str(d["shape"])): d["pivot_orbits"] for d in reference}
else:
    expected = {
        (int(n), s): int(k) for n, s, k in map(str.split, open("independent.log"))
    }
assert len(expected) == (37 if regular else 54)
counts, pivots, covers, projections = (Counter() for _ in range(4))
for n, shape, time, verdict, p, c, parts, base in map(
    str.split, open("full12.log" if regular else "pivot.log")
):
    n, p, c = int(n), int(p), int(c)
    assert verdict == "NONE" and p == expected.pop((n, shape))
    assert (int(parts), int(base)) == {
        9: (11051, 393),
        10: (43947, 593),
        12: (700075, 1181),
    }[n]
    if regular:
        assert c == reference[int(shape.split("-")[1])]["cover_checks"]
    counts[n] += 1
    pivots[n] += p
    covers[n] += c
    if "--project" in sys.argv:
        exe = Path("original" if regular else "pivot").resolve()
        projections[n] += check_projection(
            exe, Path(str(n)) / (shape + ".txt"), 4, 4 if n == 9 else 5, p // 3
        )
assert not expected
for n in sorted(counts):
    print(n, counts[n], pivots[n], covers[n], projections[n])
print(lower_counts(6, 4))
