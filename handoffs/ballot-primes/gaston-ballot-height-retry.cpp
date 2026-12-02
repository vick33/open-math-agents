#include <cstdint>
#include <array>
#include <utility>

int ballot_height(uint64_t n) {
    static const auto table = [] {
        std::array<std::pair<int, int>, 256> a{};
        for (int i = 0; i < 256; ++i) {
            int min_pref = 0, cur = 0, net = 0;
            for (int b = 0; b < 8; ++b) {
                int bit = (i >> b) & 1;
                cur += (bit ? 1 : -1);
                if (cur < min_pref) min_pref = cur;
                net += (bit ? 1 : -1);
            }
            a[i] = {min_pref, net};
        }
        return a;
    }();

    int min_pref = 0, cur = 0;
    while (n >= 256) {
        int byte = static_cast<int>(n & 0xFF);
        n >>= 8;
        int mp = table[byte].first;
        int net = table[byte].second;
        if (cur + mp < 0) return -1;
        cur += net;
        if (cur < min_pref) min_pref = cur;
    }
    while (n != 0) {
        int bit = static_cast<int>(n & 1);
        n >>= 1;
        cur += (bit ? 1 : -1);
        if (cur < 0) return -1;
        if (cur < min_pref) min_pref = cur;
    }
    return cur;
}
