#include <cstdint>
#include <utility>

std::pair<uint64_t, uint64_t> split_singletons(uint64_t u) {
    uint64_t s = 1;
    uint64_t r = u;
    for (uint64_t p = 2; p * p <= r; ++p) {
        if (r % p == 0) {
            int cnt = 0;
            while (r % p == 0) {
                r /= p;
                ++cnt;
            }
            if (cnt == 1) {
                s *= p;
            }
        }
    }
    if (r > 1) {
        s *= r;
    }
    return {s, u / s};
}
