#include <cstdint>
#include <vector>
#include <algorithm>

void sieve_segment(uint64_t lo, uint64_t hi, const std::vector<uint32_t>& primes, std::vector<uint8_t>& isprime) {
    uint64_t len = hi - lo;
    isprime.assign(len, 1);

    if (len == 0) return;

    // Handle 0 and 1
    if (lo == 0) {
        isprime[0] = 0;
        if (len > 1) isprime[1] = 0;
    } else if (lo == 1) {
        isprime[0] = 0;
    }

    for (uint32_t p : primes) {
        uint64_t p64 = static_cast<uint64_t>(p);
        if (p64 * p64 > hi) break;

        // Find the first multiple of p in [lo, hi)
        uint64_t start;
        if (lo % p64 == 0) {
            start = lo;
        } else {
            start = lo + (p64 - (lo % p64));
        }

        // Ensure we start at p*p or later to avoid marking p itself
        uint64_t pp = p64 * p64;
        if (start < pp) {
            start = pp;
        }

        // Mark multiples of p
        for (uint64_t x = start; x < hi; x += p64) {
            isprime[x - lo] = 0;
        }
    }
}
