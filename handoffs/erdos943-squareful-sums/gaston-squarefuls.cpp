#include <vector>
#include <cstdint>
#include <algorithm>
#include <cmath>

std::vector<uint64_t> squarefuls(uint64_t limit) {
    if (limit == 0) return {};
    
    std::vector<uint64_t> result;
    
    // Generate all squarefree numbers b up to limit
    // b is squarefree if it's not divisible by any square > 1
    // We need b^3 <= limit, so b <= cbrt(limit)
    
    // Find max b such that b^3 <= limit
    uint64_t max_b = 1;
    while (max_b <= limit / (max_b * max_b)) {
        max_b++;
    }
    max_b--; // now max_b^3 <= limit
    
    // Sieve for squarefree numbers up to max_b
    std::vector<bool> is_squarefree(max_b + 1, true);
    is_squarefree[0] = false;
    if (max_b >= 1) is_squarefree[1] = true;
    
    for (uint64_t p = 2; p * p <= max_b; p++) {
        if (is_squarefree[p]) {
            uint64_t p2 = p * p;
            for (uint64_t j = p2; j <= max_b; j += p2) {
                is_squarefree[j] = false;
            }
        }
    }
    
    // Collect squarefree b values
    std::vector<uint64_t> squarefree_bs;
    for (uint64_t b = 1; b <= max_b; b++) {
        if (is_squarefree[b]) {
            squarefree_bs.push_back(b);
        }
    }
    
    // For each squarefree b, find all a such that a^2 * b^3 <= limit
    // a^2 <= limit / b^3, so a <= sqrt(limit / b^3)
    for (uint64_t b : squarefree_bs) {
        uint64_t b3 = b * b * b;
        if (b3 > limit) continue;
        
        uint64_t max_a2 = limit / b3;
        // a <= sqrt(max_a2)
        uint64_t max_a = 1;
        while (max_a <= max_a2 / max_a) {
            max_a++;
        }
        max_a--; // now max_a^2 <= max_a2
        
        for (uint64_t a = 1; a <= max_a; a++) {
            uint64_t val = a * a * b3;
            if (val <= limit) {
                result.push_back(val);
            }
        }
    }
    
    // Sort and remove duplicates
    std::sort(result.begin(), result.end());
    result.erase(std::unique(result.begin(), result.end()), result.end());
    
    return result;
}
