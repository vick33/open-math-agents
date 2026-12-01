#include <cstdint>
#include <unordered_map>

uint64_t count_self_shuffles(int n, uint32_t root) {
    using Mask = uint32_t;
    using Count = uint64_t;



    Mask adv1[51][2] = {};
    Mask adv2[51][2] = {};

    for (int t = 0; t <= 2 * n; ++t) {
        for (int b = 0; b <= 1; ++b) {
            Mask m1 = 0, m2 = 0;
            for (int i = 0; i <= n; ++i) {
                if (i < n) {
                    int bit = (root >> i) & 1;
                    if (bit == b) m1 |= (1u << i);
                }
                int j = t - i;
                if (j >= 0 && j < n) {
                    int bit = (root >> j) & 1;
                    if (bit == b) m2 |= (1u << i);
                }
            }
            adv1[t][b] = m1;
            adv2[t][b] = m2;
        }
    }

    std::unordered_map<Mask, Count> dp;
    dp[1u] = 1; // t=0, mask=1 (bit 0 set: 0 from copy1, 0 from copy2)

    for (int t = 0; t < 2 * n; ++t) {
        std::unordered_map<Mask, Count> next_dp;
        for (const auto& [mask, cnt] : dp) {
            for (int b = 0; b <= 1; ++b) {
                Mask new_mask = ((mask & adv1[t][b]) << 1) | (mask & adv2[t][b]);
                if (new_mask != 0) {
                    next_dp[new_mask] += cnt;
                }
            }
        }
        dp = std::move(next_dp);
    }

    Count total = 0;
    for (const auto& [mask, cnt] : dp) {
        total += cnt;
    }
    return total;
}
