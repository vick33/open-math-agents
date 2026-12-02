import math
from itertools import combinations

def primitive_weight(n, k):
    d = math.gcd(n, k)
    if d == 1:
        return math.comb(n, k)
    primes = []
    temp = d
    p = 2
    while p * p <= temp:
        if temp % p == 0:
            primes.append(p)
            while temp % p == 0:
                temp //= p
        p += 1
    if temp > 1:
        primes.append(temp)
    result = 0
    for r in range(len(primes) + 1):
        for subset in combinations(primes, r):
            product = 1
            for v in subset:
                product *= v
            sign = -1 if r % 2 else 1
            result += sign * math.comb(n // product, k // product)
    return result
