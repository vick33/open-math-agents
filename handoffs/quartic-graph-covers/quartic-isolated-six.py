"""Verify the isolated-pentagon restriction for six sheets, directly from the base."""
from pathlib import Path
import json

root = Path(__file__).parent
n = 21
edge_rows = (root / "quartic-double-brinkmann.txt").read_text().split()
edges = [tuple(map(int, edge_rows[4+i*3:6+i*3])) for i in range(42)]
assert len(set(tuple(sorted(e)) for e in edges)) == 42
patterns = json.loads((root / "quartic-four-brinkmann.json").read_text())["direct"]
masks = set()
for independent, cycles in patterns:
    assert all(not ((independent >> u) & (independent >> v) & 1) for u, v in edges)
    assert len(cycles) == 1
    mask, = cycles
    ring = [e for i, e in enumerate(edges) if mask >> i & 1]
    assert len(ring) == 5
    ring_vertices = {v for e in ring for v in e}
    assert len(ring_vertices) == 5
    assert all(sum(v in e for e in ring) == 2 for v in ring_vertices)
    masks.add(mask)
    remaining = set(range(n)) - {v for v in range(n) if independent >> v & 1}
    found = False
    while remaining:
        start = min(remaining)
        parity = {start: 0}
        queue = [start]
        remaining.remove(start)
        bipartite = True
        for u in queue:
            for a, b in edges:
                if u not in (a, b):
                    continue
                v = b if u == a else a
                if independent >> v & 1:
                    continue
                if v not in parity:
                    parity[v] = 1 - parity[u]
                    remaining.remove(v)
                    queue.append(v)
                elif parity[v] == parity[u]:
                    bipartite = False
        if not bipartite:
            assert not found and ring_vertices <= parity.keys()
            assert sum(a in parity and b in parity for a, b in edges) == len(parity)
            found = True
    assert found

basis = {}
for m in sorted(masks):
    while m:
        i = m.bit_length() - 1
        if i not in basis:
            basis[i] = m
            break
        m ^= basis[i]
assert (len(patterns), len(masks), len(basis)) == (28, 21, 14)
print(f"{len(patterns)} independent sets, {len(masks)} isolatable pentagons, binary rank {len(basis)}, {2**(42-21+1-len(basis))} sign classes")
