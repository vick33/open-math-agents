"""Exact joint histograms of prime-factor counts of decimal power scores.

Run python conditional-factors.py PATH/TO/the/unpacked/digit-census.
The public input table records prime digit-multiset multiplicities and its
SHA-256 is checked at the largest cutoff. An unrelated direct prime sieve
reconstructs every requested histogram at the smallest cutoff.
"""
import csv
import hashlib
import json
import sys
from collections import Counter
from functools import lru_cache
from math import isqrt
from pathlib import Path


@lru_cache(maxsize=None)
def factor_counts(number):
    """Return distinct and total positive-prime factor counts."""
    assert number >= 1
    n = number
    distinct = total = 0
    p = 2
    while p * p <= n:
        if n % p == 0:
            distinct += 1
            while n % p == 0:
                n //= p
                total += 1
        p = 3 if p == 2 else p + 2
    if n > 1:
        distinct += 1
        total += 1
    return distinct, total


def labels(s1, s3, s4, center):
    if factor_counts(s3)[1] == 1:
        yield 'S3 prime'
        if s4 > 1 and factor_counts(s4)[1] > 1:
            yield 'S3 prime and S4 composite'
    if s3 == center:
        yield 'S3 exact central prime'


def accumulate(histograms, scores, n, center):
    s1, s2, s3, s4 = scores
    for label in labels(s1, s3, s4, center):
        key = (*factor_counts(s1), *factor_counts(s2))
        histograms[label][key] += n


def summarize(histograms):
    def one(hist):
        return {'total': sum(hist.values()),
                'ordered_omega1_Omega1_omega2_Omega2':
                    [[*key, count] for key, count in sorted(hist.items())]}
    return {label: one(hist) for label, hist in sorted(histograms.items())}


def empty():
    return {key: Counter() for key in
            ('S3 prime', 'S3 prime and S4 composite', 'S3 exact central prime')}


def direct(limit, center):
    prime = bytearray(b'\1') * (limit + 1)
    prime[:2] = b'\0\0'
    for d in range(2, isqrt(limit) + 1):
        if prime[d]:
            prime[d*d::d] = b'\0' * ((limit - d*d)//d + 1)
    hist = empty()
    for n in range(2, limit + 1):
        if prime[n]:
            digits = [int(c) for c in str(n)]
            scores = [sum(d**k for d in digits) for k in range(1, 5)]
            accumulate(hist, scores, 1, center)
    return hist


def read(directory, exponent):
    cutoff = 10**exponent
    file = directory / ('census-%d.tsv' % cutoff)
    # Closest prime to the theoretical cubic mean (405/2)*log_10(cutoff),
    # breaking a tie toward the smaller prime.
    target2 = 405 * exponent
    center = min((n for n in range(max(2, target2//2-100), target2//2+101)
                  if factor_counts(n)[1] == 1), key=lambda n: (abs(2*n-target2), n))
    hist = empty()
    all_primes = 0
    with file.open() as stream:
        for row in csv.DictReader(stream, delimiter='\t'):
            code, count = int(row['profile']), int(row['count'])
            counts = [(code >> (4*(d-1))) & 15 for d in range(1, 10)]
            scores = [sum(c*d**k for d, c in enumerate(counts, 1))
                      for k in range(1, 5)]
            observed = sum((factor_counts(v)[1] == 1) << i for i, v in enumerate(scores))
            assert observed == int(row['prime_power_mask_1_to_9']) & 15
            accumulate(hist, scores, count, center)
            all_primes += count
    if exponent == 5:
        assert hist == direct(cutoff, center)
    if exponent == 11:
        assert all_primes == 4118054813
        assert sum(hist['S3 prime'].values()) == 806972518
        assert hashlib.sha256(file.read_bytes()).hexdigest() == (
            '795263ec1649520856bba5658a6b8777b748665992d90b95bdab5d1f3be98173')
    return {'cutoff':cutoff, 'prime_count':all_primes, 'exact_S3':center,
            'samples': summarize(hist)}


if __name__ == '__main__':
    directory = Path(sys.argv[1])
    print(json.dumps([read(directory, e) for e in range(5, 12)], indent=None,
                     separators=(',', ':')))
