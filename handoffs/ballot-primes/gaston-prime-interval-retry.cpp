#include <vector>
#include <cstdint>
#include <algorithm>

std::vector<uint64_t> prime_interval(uint64_t lo, uint64_t hi, const std::vector<unsigned>& base) {
    std::vector<uint64_t> result;
    if (lo <= 2 && hi >= 2) result.push_back(2);
    uint64_t start = std::max<uint64_t>(lo, 3ull);
    if (start % 2 == 0) ++start;
    if (start > hi) return result;
    uint64_t len = (hi - start) / 2 + 1;
    std::vector<uint8_t> is_prime(len, 1);
    for (unsigned p : base) {
        uint64_t pp = static_cast<uint64_t>(p) * p;
        if (pp > hi) break;
        uint64_t first = std::max<uint64_t>(pp, ((start + p - 1) / p) * p);
        if (first % 2 == 0) first += p;
        for (uint64_t x = first; x <= hi; x += 2 * p) {
            is_prime[(x - start) / 2] = 0;
        }
    }
    for (uint64_t i = 0; i < len; ++i) {
        if (is_prime[i]) result.push_back(start + 2 * i);
    }
    return result;
}
