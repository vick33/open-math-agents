#include <vector>
#include <algorithm>
#include <cmath>

std::vector<uint64_t> triples(uint64_t lo, uint64_t hi, const std::vector<unsigned>& primes) {
    std::vector<uint64_t> result;
    uint64_t range = hi - lo + 1;
    if (range == 0) return result;

    std::vector<uint64_t> rem(range);
    std::vector<int> count(range, 0);

    for (uint64_t i = 0; i < range; ++i) {
        rem[i] = lo + i;
    }

    uint64_t limit = static_cast<uint64_t>(std::sqrt(hi)) + 1;

    for (unsigned p : primes) {
        if (static_cast<uint64_t>(p) > limit) break;
        uint64_t p64 = static_cast<uint64_t>(p);

        // Find the first multiple of p >= lo
        uint64_t start = (lo + p64 - 1) / p64 * p64;
        if (start < lo) start += p64; // Handle potential overflow, though unlikely with these constraints

        for (uint64_t j = start; j <= hi; j += p64) {
            uint64_t idx = j - lo;
            while (rem[idx] % p64 == 0) {
                rem[idx] /= p64;
                count[idx]++;
            }
        }
    }

    for (uint64_t i = 0; i < range; ++i) {
        if (rem[i] > 1) {
            count[i]++;
        }
        if (count[i] == 3) {
            result.push_back(lo + i);
        }
    }

    return result;
}
