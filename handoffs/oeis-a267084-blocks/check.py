"""Exact finite-torus enumeration and illustrative prime-sum Fourier values."""
import cmath
import math
from fractions import Fraction

def finite_grid():
    tests = 0
    for q in (7, 11, 16, 23, 31, 47, 64):
        for width in range(1, (q-1)//2+1):
            for steps in range(1, 7):
                observed = sum(all((x+j*d)%q <= width for j in range(steps+1))
                               for x in range(width+1) for d in range(q))
                m = width//steps
                expected = (2*m+1)*(width+1)-steps*m*(m+1)
                assert observed == expected, (q, width, steps, observed, expected)
                tests += 1
    print("Verified",tests,"finite start/step counts; integer moduli include even composites.")

def prime_scan():
    limit = 16_000_000
    sieve = bytearray(b"\1")*(limit+1)
    sieve[:2] = b"\0\0"
    for p in range(2,math.isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = b"\0"*((limit-p*p)//p+1)
    n = 0
    total = 0
    acc_a, acc_b = 0j, 0j
    for p in range(2,limit):
        if not sieve[p]:
            continue
        if n:
            step_a = (n*p-total)/(n*(n+1))
            step_b = p/(math.sqrt(total+p)+math.sqrt(total))
            acc_a += cmath.exp(2j*math.pi*step_a)
            acc_b += cmath.exp(2j*math.pi*step_b)
            if n in (10_000,100_000,1_000_000):
                print("N",n,"observed |mean e(first difference)|",round(abs(acc_a)/n,7),round(abs(acc_b)/n,7),
                      "limiting moduli",round(1/math.sqrt(1+math.pi**2),7),1)
            if n == 1_000_000:
                return
        total += p
        n += 1
    raise AssertionError("insufficient primes")
if __name__ == "__main__":
    finite_grid()
    prime_scan()