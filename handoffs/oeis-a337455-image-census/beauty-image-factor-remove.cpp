void factor_stats(uint64_t lo, uint64_t hi, const std::vector<unsigned>& primes, std::vector<uint8_t>& distinct, std::vector<uint8_t>& multiplicity) {
    uint64_t n = hi - lo + 1;
    distinct.assign(n, 0);
    multiplicity.assign(n, 0);

    if (n == 0) return;

    std::vector<uint64_t> remainder(n);
    for (uint64_t i = 0; i < n; ++i) {
        remainder[i] = lo + i;
    }

    // Handle 1 separately: if lo == 1, index 0 corresponds to 1
    // The problem states: For n=1 both counts zero. 
    // This likely means if the input range contains only 1, counts are zero.
    // But generally, 1 has 0 distinct prime factors and 0 total prime factors (multiplicity).
    // Our sieve logic below won't touch 1 because primes start at 2.
    // So 1 will remain with remainder=1, distinct=0, multiplicity=0. Correct.

    uint64_t limit = static_cast<uint64_t>(std::sqrt(hi)) + 1;

    for (unsigned p : primes) {
        uint64_t p64 = static_cast<uint64_t>(p);
        if (p64 > limit) break;

        uint64_t p2 = p64 * p64;
        if (p2 > hi) {
            // Only need to check if p divides the number once for distinct count
            // But we still need to remove all factors of p from remainder
            // Find first multiple of p in [lo, hi]
            uint64_t start = (lo + p64 - 1) / p64 * p64;
            for (uint64_t x = start; x <= hi; x += p64) {
                uint64_t idx = x - lo;
                if (remainder[idx] > 1) {
                    distinct[idx]++;
                    while (remainder[idx] % p64 == 0) {
                        remainder[idx] /= p64;
                        multiplicity[idx]++;
                    }
                }
            }
        } else {
            // p*p <= hi, so we can start from p*p or first multiple >= lo
            // Standard sieve optimization: start from max(p*p, first multiple >= lo)
            uint64_t start = (lo + p64 - 1) / p64 * p64;
            if (start < p2) start = p2;
            
            for (uint64_t x = start; x <= hi; x += p64) {
                uint64_t idx = x - lo;
                if (remainder[idx] > 1) {
                    distinct[idx]++;
                    while (remainder[idx] % p64 == 0) {
                        remainder[idx] /= p64;
                        multiplicity[idx]++;
                    }
                }
            }
        }
    }

    // After sieve, if remainder[i] > 1, then remainder[i] is a prime factor
    for (uint64_t i = 0; i < n; ++i) {
        if (remainder[i] > 1) {
            distinct[i]++;
            multiplicity[i]++;
        }
    }
}
