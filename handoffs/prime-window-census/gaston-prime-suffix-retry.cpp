#include <vector>
#include <cstdint>

void window_lengths(const std::vector<uint64_t>& primes, uint64_t lo, const std::vector<uint8_t>& good, std::vector<unsigned>& lengths) {
    lengths.clear();
    lengths.resize(primes.size());
    if (primes.empty()) return;

    size_t left = 0;
    for (size_t i = 0; i < primes.size(); ++i) {
        if (primes[i] == 2) {
            lengths[i] = 0;
            left = i + 1;
        } else {
            for (size_t k = i; k > left;) {
                --k;
                if (!good[(primes[k] + primes[i]) / 2 - lo]) {
                    left = k + 1;
                    break;
                }
            }
            lengths[i] = static_cast<unsigned>(i - left + 1);
        }
    }
}
