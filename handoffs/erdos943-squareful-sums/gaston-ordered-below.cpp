#include <cstdint>
#include <vector>

uint64_t ordered_below(const std::vector<uint64_t>& x, uint64_t limit) {
    const uint64_t n = x.size();
    uint64_t count = 0;
    uint64_t j = n; // right endpoint (exclusive) for v such that x[i] + x[v] <= limit
    for (uint64_t i = 0; i < n; ++i) {
        while (j > 0 && x[i] + x[j - 1] > limit) {
            --j;
        }
        count += j;
    }
    return count;
}
