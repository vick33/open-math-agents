#include <cstdint>
#include <vector>
#include <algorithm>

template <uint32_t P>
std::vector<uint32_t> hankel_normals(const std::vector<uint8_t>& s) {
    auto mod_pow = [](uint32_t base, uint32_t exp) -> uint32_t {
        uint64_t result = 1;
        uint64_t b = base;
        while (exp) {
            if (exp & 1) result = (result * b) % P;
            b = (b * b) % P;
            exp >>= 1;
        }
        return static_cast<uint32_t>(result);
    };

    std::vector<uint32_t> C(1, 1);
    std::vector<uint32_t> B(1, 1);
    uint32_t L = 0;
    uint32_t lag = 1;
    uint32_t oldInverse = 1;
    std::vector<uint32_t> result;

    for (uint32_t i = 0; i < static_cast<uint32_t>(s.size()); ++i) {
        uint64_t sum = s[i];
        for (uint32_t j = 1; j <= L && j < static_cast<uint32_t>(C.size()); ++j) {
            sum += static_cast<uint64_t>(C[j]) * s[i - j];
        }
        uint32_t d = static_cast<uint32_t>(sum % P);

        if (d == 0) {
            ++lag;
            continue;
        }

        bool jump = (2 * L <= i);
        std::vector<uint32_t> oldC;
        if (jump) {
            oldC = C;
        }

        uint32_t k = static_cast<uint32_t>((static_cast<uint64_t>(d) * oldInverse) % P);

        size_t newSize = std::max(C.size(), B.size() + lag);
        C.resize(newSize, 0);

        for (size_t j = 0; j < B.size(); ++j) {
            uint64_t prod = static_cast<uint64_t>(k) * B[j];
            uint32_t val = static_cast<uint32_t>(prod % P);
            uint32_t& target = C[j + lag];
            if (target >= val) {
                target -= val;
            } else {
                target = static_cast<uint32_t>(P - (val - target));
            }
        }

        if (jump) {
            B = std::move(oldC);
            L = i + 1 - L;
            oldInverse = mod_pow(d, P - 2);
            lag = 1;
            result.push_back(L);
        } else {
            ++lag;
        }
    }

    return result;
}

