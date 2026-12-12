"""Recognize complete 1-Dollo instances with only doubletons as nontrivial supports."""

from itertools import combinations
from test_recognize import catalogue


def accepts(n, edges):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    unseen = set(range(n))
    while unseen:
        u = unseen.pop()
        component = [u]
        for x in component:
            for y in adj[x]:
                if y in unseen:
                    unseen.remove(y)
                    component.append(y)
        branch = [x for x in component if len(adj[x]) >= 3]
        if len(branch) > 1:
            return False
        if not branch:
            if len(component) >= 4 and all(len(adj[x]) == 2 for x in component):
                return False
            continue
        (v,) = branch
        if len(adj[v]) != 3:
            return False
        if sum(len(adj[x]) == 1 for x in adj[v]) >= 2:
            continue
        if not any(
            adj[a] == {b, v} and adj[b] == {a, v} for a, b in combinations(adj[v], 2)
        ):
            return False
    return True


def classify(edges):
    # Used on minimal failures only.
    v = set().union(*edges)
    deg = [sum(x in e for e in edges) for x in v]
    if max(deg) == 2:
        return "cycle-" + str(len(v))
    if max(deg) == 4:
        return "four-star"
    if deg.count(3) == 1:
        return "arms-1-2-2"
    if len(edges) == len(v):
        return "bull"
    return "double-fork-" + str(len(v) - 5)


def exhaustive(n):
    from collections import Counter

    labels = list(combinations(range(n), 2))
    displays = catalogue(n)
    pairs = [displays[(1 << a) | (1 << b)] for a, b in labels]
    answers = bytearray(1 << len(labels))
    obs = Counter()

    def visit(i, es, used, witnesses):
        if i == len(labels):
            ok = accepts(n, es)
            assert ok == bool(witnesses), (n, es, ok)
            answers[used] = ok
            if not ok and all(
                answers[used ^ (1 << j)] for j in range(i) if used >> j & 1
            ):
                obs[classify(es)] += 1
            return
        visit(i + 1, es, used, witnesses)
        es.append(labels[i])
        visit(i + 1, es, used | (1 << i), witnesses & pairs[i])
        es.pop()

    visit(0, [], 0, displays[0])
    print(n, len(answers), sum(answers), dict(sorted(obs.items())), flush=True)


if __name__ == "__main__":
    for n in range(1, 8):
        exhaustive(n)
