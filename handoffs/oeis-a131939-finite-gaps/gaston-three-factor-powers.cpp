#include <cstdint>
#include <vector>

std::vector<uint64_t> triples(uint64_t lo, uint64_t hi, const std::vector<unsigned>& primes) {
    uint64_t len = hi - lo + 1;
    std::vector<uint64_t> smallPart(len, 1);
    std::vector<uint8_t> omega(len, 0);

    for (unsigned p : primes) {
        uint64_t pp = static_cast<uint64_t>(p);
        if (pp * pp > hi) break;

        // Find the first multiple of pp in [lo, hi]
        uint64_t first = ((lo + pp - 1) / pp) * pp;
        if (first < lo) first = lo; // shouldn't happen with the formula, but safe

        // Process powers: p^1, p^2, p^3, ...
        uint64_t power = pp;
        while (power <= hi) {
            // For each multiple of 'power' in [lo, hi], multiply smallPart by p and increment omega
            uint64_t m = ((lo + power - 1) / power) * power;
            for (; m <= hi; m += power) {
                uint64_t idx = m - lo;
                smallPart[idx] *= p;
                omega[idx]++;
            }
            // Check for overflow before next multiply
            if (power > hi / pp) break;
            power *= pp;
        }
    }

    std::vector<uint64_t> result;
    for (uint64_t i = 0; i < len; ++i) {
        uint64_t n = lo + i;
        uint8_t cnt = omega[i];
        // If smallPart[i] < n, there's a remaining large prime factor
        if (smallPart[i] < n) {
            cnt++;
        }
        if (cnt == 3) {
            result.push_back(n);
        }
    }

    return result;
}
