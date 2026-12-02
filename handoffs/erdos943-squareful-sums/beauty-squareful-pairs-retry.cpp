#include <vector>
#include <cstdint>
#include <algorithm>

std::vector<std::pair<uint64_t, uint64_t>> ordered_squareful_pairs(const std::vector<uint64_t>& sorted_terms, uint64_t target) {
    std::vector<std::pair<uint64_t, uint64_t>> result;
    if (sorted_terms.empty()) {
        return result;
    }

    size_t n = sorted_terms.size();
    // Use two pointers: i starts at 0, j starts at n (cursor points to right of last element)
    // We need to find all pairs (a, b) such that a + b = target.
    // Since the vector is sorted and contains unique nonnegative values, we can use a two-pointer approach.
    // However, the problem asks for ALL ordered pairs including both orientations.
    // If a != b, we have (a, b) and (b, a). If a == b, we have (a, a).
    // The vector is sorted unique, so we can iterate with two pointers to find pairs.
    
    size_t i = 0;
    size_t j = n; // j is the cursor, valid index is j-1
    
    while (i < j) {
        uint64_t a = sorted_terms[i];
        uint64_t b = sorted_terms[j - 1];
        
        if (a + b == target) {
            if (a == b) {
                // Only one pair (a, a)
                result.push_back({a, b});
                i++;
                j--;
            } else {
                // Two pairs: (a, b) and (b, a)
                // Since we need to return by increasing a, and a < b (because i < j and sorted unique),
                // we add (a, b) first, then (b, a).
                result.push_back({a, b});
                result.push_back({b, a});
                i++;
                j--;
            }
        } else if (a + b < target) {
            // Need larger sum, move i forward
            i++;
        } else {
            // Need smaller sum, move j backward
            j--;
        }
    }
    
    return result;
}
