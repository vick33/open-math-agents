"""1-Dollo recognition and independent checking of positive and negative certificates.

The input uses positive row count n and one n-bit support mask per column.
The root is zero. Zeros in a whole column are allowed (gain and loss on stem).
The implementation uses only Python's standard library.
"""

from itertools import combinations


def crosses(a, b):
    return bool(a & b and a & ~b and b & ~a)


def parts(H):
    """Children inside the current hierarchy, indexed by parent."""
    children = {a: [] for a in H}
    for c in H:
        parent = min(
            (a for a in H if a != c and c & a == c), key=int.bit_count, default=None
        )
        if parent is not None:
            children[parent].append(c)
    return children


def initial(n, cols):
    if n < 1 or any(s < 0 or s >= 1 << n for s in cols):
        raise ValueError("use at least one row and n-bit supports")
    return list(dict.fromkeys([(1 << n) - 1] + [1 << i for i in range(n)]))


def trial(H, cols, pair):
    """Start from closed H. Record one rule per new set, stopping at conflict."""
    old = len(H)
    work = H + [pair]
    trace = []
    # Each support has a unique forced (gain, loss) after its first crossing.
    fixed = [None] * len(cols)
    for i, a in enumerate(work):
        if i < old:
            continue
        for j, s in enumerate(cols):
            if not crosses(a, s):
                continue
            targets = (a | s, a & ~s)
            if targets == fixed[j]:
                continue
            for side, c in enumerate(targets):
                if c in work:
                    continue
                trace.append((i, j, side))
                for k, other in enumerate(work):
                    if crosses(c, other):
                        return None, (trace, k)
                work.append(c)
            if fixed[j] is not None:
                raise AssertionError("two different forced witnesses in a hierarchy")
            fixed[j] = targets
    return work, None


def recognize(n, supports, stats=None):
    """Return (True, losses) or (False, (row indices, traces))."""
    cols = list(supports)
    H = initial(n, cols)
    # H grows only by appending. Its list indices are stable.
    pos = {}
    rejected = [bytearray(2 * n) for _ in range(2 * n)]
    trials = hits = 0
    while True:
        pos.update((x, i) for i, x in enumerate(H))
        forks = parts(H)
        node = next((p for p in H if len(forks[p]) >= 3), None)
        if node is None:
            losses = []
            for s in cols:
                if not s:
                    losses.append(H[0])
                else:
                    gain = min((a for a in H if a & s == s), key=int.bit_count)
                    losses.append(gain ^ s)
            result = True, losses
            break
        for a, b in combinations(forks[node], 2):
            c = a | b
            if rejected[pos[a]][pos[b]]:
                hits += 1
                continue
            trials += 1
            new, _ = trial(H, cols, c)
            if new is not None:
                H = new
                break
            rejected[pos[a]][pos[b]] = 1
        else:
            # Project to one original representative per blocked child.
            # Re-prove failure using only the singletons and root on those rows.
            rows = [(c & -c).bit_length() - 1 for c in forks[node]]
            subcols = [
                sum(((s >> r) & 1) << j for j, r in enumerate(rows)) for s in cols
            ]
            start = initial(len(rows), subcols)
            traces = []
            for x, y in combinations(range(len(rows)), 2):
                new, trace = trial(start, subcols, (1 << x) | (1 << y))
                if new is not None:
                    raise AssertionError("a local closure would lift to the hierarchy")
                traces.append(trace)
            result = False, (rows, traces)
            break
    if stats is not None:
        stats.update(trials=trials, skipped=hits, clades=len(H))
    return result


def check(n, supports, answer):
    """Check a certificate without performing trial search. Reject malformed data."""
    cols = list(supports)
    initial(n, cols)

    def conflict(x, y):
        return (x & y) not in (0, x, y)

    def laminar(family):
        return all(not conflict(a, b) for a, b in combinations(family, 2))

    try:
        yes, data = answer
        if yes is True:
            if len(data) != len(cols):
                return False
            events = set()
            for s, loss in zip(cols, data):
                if not (0 <= loss < 1 << n) or loss & s or not (s | loss):
                    return False
                events.update((s | loss, loss))
            return laminar(events)
        if yes is not False:
            return False
        rows, traces = data
        d = len(rows)
        if not (3 <= d <= n and len(set(rows)) == d):
            return False
        if not all(type(r) is int and 0 <= r < n for r in rows):
            return False
        if len(traces) != d * (d - 1) // 2:
            return False
        # The proof uses only the input restricted to the given rows.
        # Start from one hypothetical cherry per trace. No search state is trusted.
        leaves = [1 << i for i in range(d)]
        universe = (1 << d) - 1
        cols = [sum(b for r, b in zip(rows, leaves) if s & (1 << r)) for s in cols]
        for (u, v), (steps, k) in zip(combinations(leaves, 2), traces):
            derived = [universe] + leaves + [u | v]
            if not 1 <= len(steps) <= d - 2:
                return False
            for i, j, which in steps:
                if not (
                    0 <= i < len(derived) and 0 <= j < len(cols) and which in (0, 1)
                ):
                    return False
                x, y = derived[i], cols[j]
                if not conflict(x, y):
                    return False
                derived.append((x | y) if which == 0 else (x ^ (x & y)))
            if not 0 <= k < len(derived) - 1 or not conflict(derived[k], derived[-1]):
                return False
        return True
    except (TypeError, ValueError, IndexError, KeyError):
        return False
