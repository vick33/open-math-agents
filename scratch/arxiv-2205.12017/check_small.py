"""Build or verify a finite decision certificate for quotient orders 2, 3, 4."""
import argparse
import gzip
import json
import random
from itertools import combinations
from pathlib import Path


def data(q):
    m = 2*q+2
    blocks = [sum(1 << x for x in c) for c in combinations(range(m), q)]
    lookup = {b: i for i, b in enumerate(blocks)}
    neighbors = [sum(1 << j for j, c in enumerate(blocks)
                     if (b & c).bit_count() >= q-1) for b in blocks]
    return m, blocks, lookup, neighbors


def order_windows(order, q, m, lookup):
    assert sorted(order) == list(range(m))
    # A length-2q interval omits the first two, last two, or the end pair.
    for i, j in [(0, 1), (-2, -1), (0, -1)]:
        assert order[i]//2 != order[j]//2
    return sum(1 << lookup[sum(1 << x for x in order[i:i+q])]
               for i in range(m-q+1))


def generate(q):
    m, blocks, lookup, neighbors = data(q)
    rng = random.Random(35191 + q)
    orders = {}
    while len(orders) < min(5000, {2:100, 3:1500, 4:5000}[q]):
        a = rng.sample(range(m), m)
        if any(a[i]//2 == a[j]//2 for i,j in [(0,1), (-2,-1), (0,-1)]):
            continue
        v = order_windows(a, q, m, lookup)
        orders[v] = a
    candidates = list(orders.items())
    cache = {}

    def visit(selected, forbidden):
        if selected in cache:
            return cache[selected]
        best = m+1
        for windows, a in candidates:
            if windows & selected:
                continue
            possible = windows & ~forbidden
            count = possible.bit_count()
            if count < best:
                best, choice, todo = count, a, possible
                if best == 0:
                    break
        assert best <= m, (q, selected, len(cache))
        children = []
        while todo:
            bit = todo & -todo
            todo ^= bit
            children.append(visit(selected | bit, forbidden | neighbors[bit.bit_length()-1]))
        node = len(nodes)
        nodes.append([choice, children])
        cache[selected] = node
        return node

    nodes = []
    root = visit(0, 0)
    return {'q':q, 'root':root, 'nodes':nodes}


def verify(cert):
    q = cert['q']
    m, blocks, lookup, _ = data(q)
    nodes = cert['nodes']
    checked = set()

    def visit(index, selected):
        if (index, selected) in checked:
            return
        assert 0 <= index < len(nodes)
        order, children = nodes[index]
        # Independent sliding-window and compatibility calculations.
        assert len(order) == m and set(order) == set(range(m))
        assert all(order[i] ^ 1 != order[j] for i,j in [(0,1), (-2,-1), (0,-1)])
        windows = [frozenset(order[j:j+q]) for j in range(m-q+1)]
        known = [frozenset(i for i in range(m) if b >> i & 1) for b in selected]
        assert all(w != a for w in windows for a in known)
        possible = [w for w in windows if all(len(w & a) < q-1 for a in known)]
        bits = [sum(1 << i for i in w) for w in possible]
        bits.sort(key=lookup.__getitem__)
        assert len(bits) == len(children)
        for child,b in zip(children,bits):
            assert child < index
            visit(child, tuple(sorted((*selected, b))))
        checked.add((index, selected))

    visit(cert['root'], ())
    assert len(checked) == len(nodes)
    return len(nodes)


if __name__ == '__main__':
    args = argparse.ArgumentParser()
    args.add_argument('certificate', type=Path)
    args.add_argument('--generate', action='store_true')
    opt = args.parse_args()
    if opt.generate:
        tables = [generate(q) for q in (2,3,4)]
        opt.certificate.write_bytes(gzip.compress(json.dumps(tables,separators=(',',':')).encode(),mtime=0))
    tables = json.loads(gzip.decompress(opt.certificate.read_bytes()))
    assert [c['q'] for c in tables] == [2,3,4]
    print(json.dumps({c['q']:verify(c) for c in tables}))
