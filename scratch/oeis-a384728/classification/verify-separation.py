#!/usr/bin/env python3
"""Replay the finite parts of the conventional proof against the signed Lean certificate."""
import argparse
import ast
import csv
import importlib.util
import math
from pathlib import Path
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

parser = argparse.ArgumentParser()
parser.add_argument("source", type=Path, help="directory containing ShuffleCompactTyped2.lean")
parser.add_argument("--full", action="store_true", help="recompute the finite global maxima and exact two-word counts")
parser.add_argument("--jobs", type=int, default=3)
args = parser.parse_args()
root = args.source.resolve()
data = root / "independent"

def lean(name):
    return (root / (name + ".lean")).read_text(encoding="utf-8")

def terminal(r, d):
    e = r - d // 2
    word = [i // 2 % 2 for i in range(2 * r)]
    pairs = {((), ())}
    for b in reversed(word):
        nxt = set()
        for x, y in pairs:
            for a, c in (((b,)+x, y), (x, (b,)+y)):
                if len(a) > e or len(c) > d + e:
                    continue
                short, long = sorted((a, c), key=len)
                if not short or long[-len(short):] == short:
                    nxt.add((a, c))
        pairs = nxt
    groups = Counter(y[:d] for x,y in pairs if len(x)==e and y[d:]==x)
    sq = sum(v*v for v in groups.values())
    return math.isqrt(sq) + (math.isqrt(sq)**2 < sq)

tables, caps = [], []
for r in range(14):
    text = lean(f"Gap10R{r:02}Data")
    tab = ast.literal_eval(text.split("def a : Array (Array Nat) := ")[1].split("def V")[0].replace("#[", "["))
    tables.append(tab)
    caps.append(int(text.split("def cap : ℕ := ")[1].split()[0]))
    assert all(terminal(r,d) <= tab[0][d//2] for d in range(0,2*r+1,2))
    assert max(tab[-1]) <= caps[-1]
source = lean("ShuffleCompactTyped2")
mat = ast.literal_eval(source.split("def exactRows : List (List ℕ) := ")[1].split("def exactBound")[0].strip())

def weight(g,j):
    g = min(28,g); l = 28-j; k = min(g,l)
    if j>14: j,k=l,j-(l-k)
    return mat[j][k-(28-2*j)]

for r, tab in enumerate(tables):
    for k in range(10):
        old, nxt = tab[k:k+2]
        for half, cap in enumerate(nxt):
            g=2*half
            total=sum(weight(g,j)*old[(g+2*j-28)//2] for j in range(29)
                      if 0 <= (g+2*j-28)//2 < len(old))
            assert total <= 10000*cap

def upper(n):
    k,r=divmod(n,14)
    return tables[r][k][0] if k<=10 else 1023**(k-10)*caps[r]

packed = []
for parity in ("Even","Odd"):
    entries = lean("Boundary49"+parity+"Chunk00").split("def time00 : Array Nat := #[")[1].split("]")[0]
    nums = [int(x.strip(),0) for x in entries.split(",") if x.strip()]
    packed.append((nums[1],nums[3]))

for n in range(49,119):
    lower=sum((z>>(81*(n-4)))%2**81 for z in packed[n%2])
    assert upper(n) < lower
A,B = 59098996000*1903,103
def check(n, mult, denom=1):
    return B*50**(n-65)*mult*upper(n) < A*83**(n-65)*denom
assert all(check(n,1) for n in range(119,154))
assert all(check(n,2**((n-153)//59)) for n in range(154,154+826))
assert 50**826 * (2**14*1023**59) <= 83**826
assert all(check(n,20237**(n-154),20000**(n-154)) for n in range(154,168))
assert 50**14 * 20237**14 * 1023 <= 83**14 * 20000**14
print("105 terminal norms, 140 transfer rows, 105 finite comparisons, both exponential inductions verified", flush=True)

if args.full:
    expected=[1,1,1,2,3,4,6,9,13,19,28,42,62,94,135]
    for n, value in enumerate(expected,1):
        output=subprocess.check_output([sys.executable,str(data/"outside-global.py"),str(n),str(value-1),str(n)],text=True)
        assert f"MAX {n} {value} " in output
    print("All 15 finite global maxima reproduced", flush=True)
    records={int(r["root_length"]):r for r in csv.DictReader((data/"root-counts-16-48.csv").open())}
    def check_counts(n):
        output=subprocess.check_output([sys.executable,str(data/"root-bdd-independent.py"),str(n)],text=True)
        row=records[n]
        found={z.split()[1]:int(z.split()[2]) for z in output.splitlines()}
        assert found=={"prefix":int(row["prefix_roots"]),"challenger":int(row["challenger_roots"])}
        assert found["prefix"]<found["challenger"]
        return n
    with ProcessPoolExecutor(max_workers=args.jobs) as ex:
        for n in ex.map(check_counts,range(16,49)):
            print("exact pair",n,flush=True)
