#include <vector>
#include <cstdint>
#include <cmath>

uint64_t ordered_suffix(const std::vector<uint64_t>& hit, unsigned z, unsigned count) {
    uint64_t result = 0;
    unsigned start_word = z / 64;
    unsigned end_word = (count + 63) / 64;
    
    for (unsigned w = start_word; w < end_word; ++w) {
        uint64_t word = hit[w];
        unsigned word_start = w * 64;
        unsigned word_end = (w + 1) * 64;
        
        // Determine the range of valid bits in this word
        unsigned valid_start = (w == start_word) ? z : word_start;
        unsigned valid_end = (w == end_word - 1) ? count : word_end;
        
        if (valid_start >= valid_end) {
            continue;
        }
        
        // Create mask for bits in range [valid_start, valid_end)
        // We need to handle the case where the range spans the entire word or parts
        unsigned offset = valid_start - word_start;
        unsigned length = valid_end - valid_start;
        
        // Build mask: 1s for bits [offset, offset + length)
        uint64_t mask;
        if (length == 64) {
            mask = ~0ULL;
        } else {
            // mask = ((1ULL << length) - 1) << offset;
            // But we must avoid shifting by 64
            if (length == 64) {
                mask = ~0ULL;
            } else {
                mask = ((1ULL << length) - 1) << offset;
            }
        }
        
        // Apply mask to get only valid bits in this word
        uint64_t masked_word = word & mask;
        
        // Count set bits in the masked word
        uint64_t pop = __builtin_popcountll(masked_word);
        
        // The contribution is: 1 if bit z is set, plus 2 * (number of set bits after z)
        // But wait, the problem says: "Count whether bit z is 1, plus twice the count of set bits j satisfying z<j<count"
        // This is for the entire suffix starting from z.
        // However, we are processing word by word.
        // Let's re-read: "Count whether bit z is 1, plus twice the count of set bits j satisfying z<j<count"
        // This means: result = (hit[z] ? 1 : 0) + 2 * (number of set bits in hit[z+1...count-1])
        
        // So we need to:
        // 1. Check if bit z is set
        // 2. Count all set bits from z+1 to count-1
        
        // Let's adjust the approach:
        // First, check bit z
        if (w == start_word) {
            if (word & (1ULL << (z % 64))) {
                result += 1;
            }
        }
        
        // Then, count set bits from max(z+1, word_start) to min(count, word_end)
        unsigned bit_start = (w == start_word) ? (z + 1) : word_start;
        unsigned bit_end = (w == end_word - 1) ? count : word_end;
        
        if (bit_start < bit_end) {
            unsigned offset2 = bit_start - word_start;
            unsigned length2 = bit_end - bit_start;
            
            uint64_t mask2;
            if (length2 == 64) {
                mask2 = ~0ULL;
            } else {
                mask2 = ((1ULL << length2) - 1) << offset2;
            }
            
            uint64_t masked_word2 = word & mask2;
            uint64_t pop2 = __builtin_popcountll(masked_word2);
            result += 2 * pop2;
        }
    }
    
    return result;
}
