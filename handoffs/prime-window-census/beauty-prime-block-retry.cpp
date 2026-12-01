#include <vector>
#include <cstdint>
#include <algorithm>

void window_lengths(const std::vector<uint64_t>& primes, uint64_t lo, const std::vector<uint8_t>& good, std::vector<unsigned>& lengths) {
    const size_t n = primes.size();
    if (n == 0) return;
    
    lengths.resize(n);
    
    auto is_squarefree = [](uint64_t x) -> bool {
        if (x < 2) return true;
        if ((x & 3) == 0) return false;
        for (uint64_t i = 3; i * i <= x; i += 2) {
            if (x % (i * i) == 0) return false;
        }
        return true;
    };
    
    
    for (size_t i = 0; i < n; ++i) {
        uint64_t p = primes[i];
        
        if (p == 2) {
            lengths[i] = 0;
            continue;
        }
        
        unsigned len = 1;
        
        
        
        for (int64_t j = static_cast<int64_t>(i) - 1; j >= 0; --j) {
            uint64_t candidate = primes[j];
            
            if (candidate == 2) {
                break;
            }
            
            bool compatible = true;
            for (size_t k = static_cast<size_t>(j) + 1; k <= i; ++k) {
                uint64_t p1 = candidate;
                uint64_t p2 = primes[k];
                
                uint64_t sum = p1 + p2;
                uint64_t idx = sum / 2 - lo;
                
                if (idx >= good.size()) {
                    compatible = false;
                    break;
                }
                
                if (good[idx] == 0) {
                    compatible = false;
                    break;
                }
            }
            
            if (!compatible) {
                break;
            }
            
            len = static_cast<unsigned>(i - j + 1);
        }
        
        lengths[i] = len;
    }
}
