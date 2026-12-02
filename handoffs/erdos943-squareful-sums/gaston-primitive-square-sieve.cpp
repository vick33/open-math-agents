#include <vector>
#include <cstdint>

std::vector<uint16_t> primitive_square_multiplicative(unsigned N) {
    std::vector<uint16_t> b(N + 1, 0);
    if (N < 2) return b;

    // Sieve: for each prime p, mark multiples.
    // We need to know, for each n, whether it is divisible by any prime 3 mod 4,
    // and count distinct primes 1 mod 4 dividing n.
    //
    // Approach:
    // - Use a vector<bool> or similar to track "bad" (divisible by a 3 mod 4 prime).
    // - Use a vector<uint8_t> to count distinct 1 mod 4 prime factors.
    //
    // But we need O(N log log N) and <= 600 MB. N up to 1e8.
    // vector<bool> for bad: 1e8 bits = 12.5 MB.
    // vector<uint8_t> for count: 1e8 bytes = 100 MB.
    // Total ~112.5 MB, well within 600 MB.

    std::vector<bool> bad(N + 1, false);
    std::vector<uint8_t> cnt(N + 1, 0);

    // Sieve primes up to N
    // For each prime p:
    //   if p % 4 == 3: mark all multiples of p as bad
    //   if p % 4 == 1: increment cnt for all multiples of p
    //   if p == 2: do nothing (2 is 2 mod 4, not 1 or 3)

    // We need to iterate over primes. Use a simple sieve to find primes.
    // Use vector<bool> is_prime(N+1, true)
    std::vector<bool> is_prime(N + 1, true);
    is_prime[0] = false;
    is_prime[1] = false;

    for (unsigned i = 2; (unsigned long long)i * i <= N; ++i) {
        if (is_prime[i]) {
            for (unsigned long long j = (unsigned long long)i * i; j <= N; j += i) {
                is_prime[j] = false;
            }
        }
    }

    // Now iterate over all primes and mark multiples
    for (unsigned p = 2; p <= N; ++p) {
        if (!is_prime[p]) continue;
        if (p % 4 == 3) {
            for (unsigned m = p; m <= N; m += p) {
                bad[m] = true;
            }
        } else if (p % 4 == 1) {
            for (unsigned m = p; m <= N; m += p) {
                cnt[m]++;
            }
        }
        // p == 2: skip
    }

    // Now compute b[n]
    // b[0] = 0, b[1] = 0
    // For n >= 2:
    //   if bad[n] -> 0
    //   else if n % 4 == 0 -> 0
    //   else -> 2^cnt[n]

    for (unsigned n = 2; n <= N; ++n) {
        if (bad[n] || (n % 4 == 0)) {
            b[n] = 0;
        } else {
            // 2^cnt[n], cnt[n] is small (at most ~10 for n <= 1e8)
            b[n] = static_cast<uint16_t>(1u << cnt[n]);
        }
    }

    return b;
}
