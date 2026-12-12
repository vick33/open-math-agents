"""Minimum total losses with at most one loss per character, rooted zero.
Input: n>=1, a sequence of n-bit support masks (duplicates allowed).
Result: None for impossible instances. Otherwise a loss vector, a list of indices
of forced-loss columns, and cliques of the remaining conflict graph, giving a
matching lower bound m - len(cliques). Standard library, needs recognize.py.
"""
from recognize import recognize, initial, trial, check, crosses, parts
from itertools import combinations

def clade_closure(n, cols, s):
    if not s:
        return None
    h = initial(n, cols)
    if s in h:
        return h
    return trial(h, cols, s)[0]

def feasible_graph(n, cols):
    closures = {}
    forced = []
    for i, s in enumerate(cols):
        h = clade_closure(n, cols, s)
        if h is None:
            forced.append(i)
        else:
            closures[i] = h
    graph = {i: set() for i in closures}
    for i, j in combinations(closures, 2):
        bad = any(crosses(a, cols[j]) for a in closures[i])
        if bad:
            graph[i].add(j)
            graph[j].add(i)
    return graph, forced, closures

def two_pair(g):
    # A nonedge xy whose common neighbors separate x from y.
    for x, y in combinations(g, 2):
        if y in g[x]:
            continue
        blocked = g[x] & g[y]
        seen = {x}
        todo = [x]
        while todo and y not in seen:
            step = g[todo.pop()] - blocked - seen
            todo.extend(step)
            seen.update(step)
        if y not in seen:
            return x, y
    raise AssertionError('not complete and no two-pair')

def independent_and_cover(conflict):
    # Contract two-pairs on the complement, then lift a maximum clique.
    g = {x: set(conflict) - {x} - a for x, a in conflict.items()}
    blocks = {x: [x] for x in g}
    history = []
    while any(len(a) != len(g)-1 for a in g.values()):
        x,y = two_pair(g)
        history.append((x, y, g[x].copy(), g[y].copy()))
        for v in g.pop(y):
            g[v].remove(y)
            g[v].add(x)
            g[x].add(v)
        blocks[x].extend(blocks.pop(y))
    selected = set(g)
    for x, y, ax, ay in reversed(history):
        rest = selected - {x}
        if x in selected and not rest <= ax:
            assert rest <= ay
            selected = rest | {y}
    return selected, list(blocks.values())

def solve(n, columns):
    cols = list(columns)
    yes, losses = recognize(n, cols)
    if not yes:
        return None
    graph, forced, closures = feasible_graph(n, cols)
    selected, blocks = independent_and_cover(graph)
    h = set(initial(n, cols))
    for i in selected:
        h.update(closures[i])
    # At every node, lift the restriction of one fixed display on representatives.
    display = {s | t for s,t in zip(cols, losses)} | set(losses)
    display.update(initial(n, cols))
    tree = set(h)
    for p, children in parts(h).items():
        if len(children) < 3:
            continue
        for clade in display:
            tree.add(sum(c for c in children if (c & -c) & clade))
    output = [min((a for a in tree if s & a == s), key=int.bit_count) ^ s
              if s else (1<<n)-1 for s in cols]
    assert check(n, cols, (True, output))
    assert {i for i,t in enumerate(output) if not t} == selected
    assert len(selected) == len(blocks)
    return output, forced, blocks

def audit(n, cols, result):
    # Independent lower bound check via full closures, no graph solver needed.
    losses, forced, blocks = result
    assert check(n, cols, (True, losses))
    assert sum(t != 0 for t in losses) == len(cols)-len(blocks)
    assert sorted(forced + sum(blocks, [])) == list(range(len(cols)))
    h = [clade_closure(n, cols, s) for s in cols]
    assert all(h[i] is None for i in forced)
    for b in blocks:
        assert b and all(h[i] is not None for i in b)
        for i,j in combinations(b, 2):
            assert any(crosses(a, c) for a in h[i] for c in h[j])
