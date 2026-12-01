"""Replay the three census receipts and verify the ten-prime example by trial division."""
from math import isqrt
from pathlib import Path
import re

base = Path(__file__).resolve().parent
limit = 10**11
record = re.compile(r"width (\d+) count (\d+) first_index (\d+) first_prime (\d+) last_prime (\d+)")
expected_primes = [3039932351, 3039932359, 3039932387, 3039932431, 3039932443,
                   3039932459, 3039932551, 3039932587, 3039932603, 3039932611]
oeis_prefix = [4937487, 7763129, 8572423, 8770977, 14024923, 15515130, 18297902,
               18935975, 20755826, 20986868, 22661767, 25060321, 26606907,
               28884783, 29283671]

def prime_count(n):
    """Eratosthenes on the distinct floor quotients of n."""
    r = isqrt(n)
    values = [n // k for k in range(1, r + 1)]
    values.extend(range(values[-1] - 1, 0, -1))
    counts = {v: v - 1 for v in values}
    for p in range(2, r + 1):
        previous = counts[p - 1]
        if counts[p] == previous:
            continue
        for v in values:
            if v < p * p:
                break
            counts[v] -= counts[v // p] - previous
    return counts[n]

def factors(n):
    values = []
    p = 2
    while p * p <= n:
        while n % p == 0:
            values.append(p)
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        values.append(n)
    return values

def census(lines):
    assert lines[0].split()[:3] == ["prime_limit", str(limit), "prime_count"]
    rows = [tuple(map(int, record.fullmatch(s).groups())) for s in lines[1:-1]]
    assert [r[0] for r in rows] == list(range(1, 11))
    return int(lines[0].split()[-1]), rows, list(map(int, lines[-1].split()[1:]))

def main():
    gaston = (base / "prime-window-30.log").read_bytes()
    assert gaston == (base / "prime-window-31.log").read_bytes()
    last = ("prime_limit " + str(limit) + " ").encode()
    n, rows, first = census(gaston[gaston.rindex(last):].decode().splitlines())
    assert n == prime_count(limit) == 4118054813
    assert [row[1] for row in rows] == [4118054812, 1344546790, 291917350, 43257987,
                                       4991277, 475447, 38447, 2676, 168, 12]
    assert first[:15] == oeis_prefix
    start, end = expected_primes[0], expected_primes[-1]
    assert rows[-1][2:] == (prime_count(start - 1) + 1, start, end)
    assert [q for q in range(start, end + 1) if factors(q) == [q]] == expected_primes
    sums = {p + q for p in expected_primes for q in expected_primes}
    assert len(sums) == 50
    assert all(len(factors(s)) == len(set(factors(s))) for s in sums)
    full_file = base / "prime-window-indices-100000000000.log"
    if full_file.exists():
        other_n, other_rows, indexes = census(full_file.read_text().splitlines())
        assert (n, rows) == (other_n, other_rows)
        assert sorted(set(indexes)) == indexes and len(indexes) == rows[7][1]
        assert indexes[:len(first)] == first and indexes[-1] + 7 <= n
        bfile = base / "width8-indices-100b.txt"
        if bfile.exists():
            assert [tuple(map(int, l.split())) for l in bfile.read_text().splitlines()] == list(enumerate(indexes, 1))
        print("Full width-eight index table:", len(indexes), "rows")
    print("Both census logs agree. Verified prime count, earliest width-ten rank, ten consecutive primes and 50 squarefree sums.")

if __name__ == "__main__":
    main()

