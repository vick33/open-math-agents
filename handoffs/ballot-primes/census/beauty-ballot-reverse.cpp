#include <cstdint>
#include <limits>

int reverse_ballot_height(uint64_t n) {
    if (n == 0) return 0;
    
    // Find the position of the highest set bit (0-indexed)
    // bitlen is the number of bits in the binary expansion (highest bit position + 1)
    int highest_bit = 63;
    while (highest_bit > 0 && ((n >> highest_bit) & 1) == 0) {
        highest_bit--;
    }
    int bitlen = highest_bit + 1;
    
    // Calculate total excess E = 2 * popcount(n) - bitlen
    // popcount for uint64_t
    uint64_t pop = __builtin_popcountll(n);
    int E = 2 * static_cast<int>(pop) - bitlen;
    
    // Check the ballot condition:
    // Scan from highest bit to lowest bit.
    // Let prefix sum P_k be the sum of (1 for '1', -1 for '0') for the first k bits (from highest).
    // The condition is that for every proper prefix (including empty), the prefix sum <= E.
    // Actually, the problem states: "every proper prefix sum must be <= E, including the empty prefix."
    // Empty prefix sum is 0. So we need 0 <= E.
    // Then for each subsequent prefix, its sum must be <= E.
    // If the condition holds, return E. Otherwise return -1.
    
    // Let's verify the logic.
    // The "ordinary unpadded bits" are the bits from bitlen-1 down to 0.
    // We scan from HIGHEST (bitlen-1) to LOWEST (0).
    // Let S be the running sum. Initially S = 0 (empty prefix).
    // Condition: S <= E for all prefixes.
    // After processing all bits, the final sum is E.
    // So we need S_k <= E for all k from 0 to bitlen-1 (proper prefixes).
    // The final sum is E, which is not a proper prefix, so it doesn't need to be <= E? 
    // Wait, "every proper prefix sum must be <= E". The final sum is not a proper prefix.
    // But if the final sum is E, and all proper prefixes are <= E, then the condition is satisfied.
    
    // Let's check: if at any point S > E, return -1.
    
    int S = 0;
    for (int i = highest_bit; i >= 0; i--) {
        // Check condition before adding the current bit? 
        // "every proper prefix sum must be <= E"
        // The empty prefix is a proper prefix. S=0 <= E must hold.
        // After adding the first bit, we have a prefix of length 1. Is it a proper prefix?
        // A proper prefix of the entire sequence is any prefix that is not the entire sequence.
        // So prefixes of length 0, 1, ..., bitlen-1 are proper prefixes.
        // The prefix of length bitlen is the entire sequence, sum is E.
        
        // So we check S <= E before adding the current bit? No, S is the sum of the prefix so far.
        // Before processing bit i, S is the sum of bits from highest_bit down to i+1.
        // This is a proper prefix if i > 0. If i == 0, then after processing, we have the full sequence.
        // So for i from highest_bit down to 1, S (before adding bit i) is a proper prefix sum.
        // Also S=0 (before any bits) is a proper prefix sum.
        
        // So we check S <= E at the start of each iteration.
        if (S > E) {
            return -1;
        }
        
        if ((n >> i) & 1) {
            S += 1;
        } else {
            S -= 1;
        }
    }
    
    // After the loop, S should be E.
    // We also need to check if the final sum is E? It should be by definition.
    // But let's make sure the condition held for all proper prefixes.
    // The last check was for i=1, which checked S before adding bit 0.
    // After adding bit 0, S becomes E.
    // We don't check S <= E after the last bit because it's not a proper prefix.
    
    // However, we should also ensure that the final sum is indeed E.
    // By construction, it is.
    
    // One edge case: if E < 0, then 0 <= E fails immediately.
    if (S != E) {
        // This should not happen if popcount and bitlen are correct.
        return -1;
    }
    
    return E;
}
