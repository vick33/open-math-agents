"""Verify the (q,m)=(3,9) certificate against two arbitrary triple packing families."""
import gzip
import json
from itertools import combinations
from pathlib import Path
import sys


def verify(file):
    cert=json.loads(gzip.decompress(Path(file).read_bytes()))
    triples=list(combinations(range(9),3))
    nodes=cert['nodes']
    seen=set()
    def visit(index,known):
        if (index,known) in seen:return
        assert type(index) is int and 0<=index<len(nodes)
        order,children=nodes[index]
        assert len(order)==9 and set(order)==set(range(9))
        # Family 0 has sum zero. Family 1 has sum T and comprises complements of bad six-windows.
        windows=[(0,tuple(sorted(order[i:i+3]))) for i in range(7)]
        windows.extend((1,tuple(sorted(set(order)-set(order[i:i+6])))) for i in range(4))
        assert not any(w in known for w in windows)
        possible=[(color,w) for color,w in windows
                  if all(color!=c or len(set(w)&set(block))<=1 for c,block in known)]
        possible.sort(key=lambda cw:84*cw[0]+triples.index(cw[1]))
        assert len(possible)==len(children)
        for child,w in zip(children,possible):
            assert child<index
            visit(child,tuple(sorted((*known,w))))
        seen.add((index,known))
    visit(cert['root'],())
    assert len(seen)==len(nodes)
    return len(nodes)


if __name__=='__main__':print(verify(sys.argv[1]))
