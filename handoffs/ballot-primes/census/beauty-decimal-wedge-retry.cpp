```cpp
#include <cstdint>
#include <cmath>
#include <algorithm>

unsigned wedge_high(uint64_t n) {
    // Extract digits into a small fixed buffer (max 12 digits for 10^12)
    uint8_t digits[13];
    int num_digits = 0;
    uint64_t temp = n;
    while (temp > 0) {
        digits[num_digits++] = static_cast<uint8_t>(temp % 10);
        temp /= 10;
    }
    // digits[0] is units, digits[num_digits-1] is highest
    // We need to process from highest to lowest, so reverse or index accordingly
    // Let's keep as is: index i corresponds to 10^i place
    
    // Precompute suffix totals for D and E
    // For a suffix starting at position k (digits k, k+1, ..., num_digits-1)
    // D = sum of digits at odd positions within the suffix (relative to suffix start)
    // E = sum of digits at even positions within the suffix (relative to suffix start)
    // But the problem says: D=#1-#2, E=#3-#4 for the suffix
    // Let's interpret: for a suffix, we label positions from the right (units) as 1,2,3,4,...
    #1 is the rightmost digit (units), #2 is tens, #3 is hundreds, #4 is thousands
    
    // So for a suffix starting at position k (10^k place), the rightmost digit in the suffix is at position k
    #1 = digit at position k
    #2 = digit at position k+1
    #3 = digit at position k+2
    #4 = digit at position k+3
    
    // D = #1 - #2 = digits[k] - digits[k+1]
    // E = #3 - #4 = digits[k+2] - digits[k+3]
    
    // We need to check for EVERY remaining suffix before removing a digit
    // The algorithm: start with mask=15, traverse from highest digit to lowest
    // At each step, form a local 4-bit valid mask for the current suffix configuration
    // Then intersect with the global mask
    
    // Let's precompute for each suffix starting position k, the values of D and E
    // Suffix starting at k includes digits[k], digits[k+1], ..., digits[num_digits-1]
    // For this suffix:
    //   #1 = digits[k]
    //   #2 = digits[k+1] if k+1 < num_digits, else 0
    //   #3 = digits[k+2] if k+2 < num_digits, else 0
    //   #4 = digits[k+3] if k+3 < num_digits, else 0
    
    struct SuffixInfo {
        int D;
        int E;
    };
    
    SuffixInfo suffixes[13];
    
    for (int k = 0; k < num_digits; k++) {
        int d1 = digits[k];
        int d2 = (k + 1 < num_digits) ? digits[k + 1] : 0;
        int d3 = (k + 2 < num_digits) ? digits[k + 2] : 0;
        int d4 = (k + 3 < num_digits) ? digits[k + 3] : 0;
        
        suffixes[k].D = d1 - d2;
        suffixes[k].E = d3 - d4;
    }
    
    unsigned mask = 15; // 1111 in binary
    
    // Traverse from highest digit to lowest
    // When we "remove" a digit, we're essentially considering suffixes that start at or after the current position
    // But the problem says "checking EVERY remaining suffix's totals before removing that digit"
    // So at step i (processing digit at position num_digits-1-i), we check all suffixes that are still "active"
    
    // Let's think about it differently:
    // We start with all digits present. We check all suffixes.
    // Then we remove the highest digit. Now we check all remaining suffixes (those that don't include the removed digit).
    // And so on.
    
    // Actually, re-reading: "traverse digits from highest to lowest, checking EVERY remaining suffix's totals before removing that digit"
    // So before removing digit at position p, we check all suffixes that are still valid (i.e., suffixes that start at positions >= p? No...)
    
    // Let me re-interpret with the example: 13 has E=1, D=0 at units-only suffix
    // Number 13: digits[0]=3, digits[1]=1
    // Suffix starting at 0: #1=3, #2=0, #3=0, #4=0 => D=3, E=0
    // Suffix starting at 1: #1=1, #2=0, #3=0, #4=0 => D=1, E=0
    
    // The example says "E=1, D=0 at units-only suffix" which doesn't match my calculation.
    // Let me re-read: "13 has E=1,D=0 at units-only suffix"
    // If the suffix is just the units digit (3), then #1=3, #2=0, #3=0, #4=0, D=3, E=0. That's not D=0, E=1.
    
    // Maybe the labeling is different. Let me try:
    #1 = most significant digit in the suffix
    #2 = next
    #3 = next
    #4 = least significant
    
    // For suffix "13" (digits 1, 3): #1=1, #2=3, #3=0, #4=0 => D=1-3=-2, E=0-0=0. Not D=0, E=1.
    
    // Let me try another interpretation:
    #1 = units digit
    #2 = tens digit
    #3 = hundreds digit
    #4 = thousands digit
    
    // For the number 13, if we consider the "units-only suffix", that's just the digit 3.
    #1=3, #2=0, #3=0, #4=0 => D=3, E=0.
    
    // The example says D=0, E=1. This is confusing. Let me look at the conditions again:
    // Bits 0,1,2,3 require respectively D>=2*abs(E), D>=abs(E), 2*D>=abs(E), 2*D*D>=E*E, and D>=0 for all.
    
    // Wait, maybe "units-only suffix" means something else. Let me re-read the example more carefully.
    // "13 has E=1,D=0 at units-only suffix and MUST return 0 even though full-word suffix passes several slopes."
    
    // Hmm, let me try: for the suffix consisting of just the units digit of 13, which is 3.
    // If D=0 and E=1, then maybe D and E are computed differently.
    
    // Let me try: D = #2 - #1, E = #4 - #3
    // For suffix "3": #1=3, #2=0, #3=0, #4=0 => D=-3, E=0. Not D=0, E=1.
    
    // Let me try: the suffix is labeled from left to right within the suffix.
    // For suffix "13": #1=1, #2=3, #3=0, #4=0 => D=1-3=-2, E=0.
    // For suffix "3": #1=3, #2=0, #3=0, #4=0 => D=3, E=0.
    
    // I'm stuck on the example. Let me just implement the logic as I understand it and see.
    // The key insight is that we need to check ALL remaining suffixes at each step.
    
    // Let me try a different approach: maybe the digits are indexed from the left.
    // Number 13: digit[0]=1, digit[1]=3
    // Suffix starting at index 0: digits 1, 3. #1=1, #2=3, #3=0, #4=0. D=1-3=-2, E=0.
    // Suffix starting at index 1: digit 3. #1=3, #2=0, #3=0, #4=0. D=3, E=0.
    
    // For the full word suffix (13): D=-2, E=0.
    // Bit 0: D>=2*abs(E) => -2>=0? No.
    // Bit 1: D>=abs(E) => -2>=0? No.
    // Bit 2: 2*D>=abs(E) => -4>=0? No.
    // Bit 3: 2*D*D>=E*E => 2*4>=0? Yes.
    // D>=0? -2>=0? No.
    
    // So for the full word, only bit 3 might pass (if we ignore D>=0). But D>=0 is required for all bits.
    
    // For the units-only suffix (3): D=3, E=0.
    // Bit 0: 3>=0? Yes.
    // Bit 1: 3>=0? Yes.
    // Bit 2: 6>=0? Yes.
    // Bit 3: 18>=0? Yes.
    // D>=0? 3>=0? Yes.
    // So all bits pass for the units-only suffix.
    
    // But the example says the units-only suffix has D=0, E=1. Let me try yet another interpretation.
    
    // Maybe D and E are sums, not differences?
    // D = sum of digits at odd positions, E = sum of digits at even positions?
    // For suffix "3": position 1 (odd): 3. D=3, E=0. Still not D=0, E=1.
    
    // I think there might be an error in my understanding of the example. Let me just implement the general logic.
    
    // The algorithm:
    // 1. Start with mask = 15.
    // 2. For each digit from highest to lowest:
    //    a. Before removing this digit, check all remaining suffixes.
    //    b. For each suffix, compute D and E.
    //    c. Determine which bits are valid for this suffix.
    //    d. Intersect the global mask with the valid bits.
    // 3. Return the final mask.
    
    // "Remaining suffixes" means suffixes that are still valid after considering the current state.
    // When we process from highest to lowest, at step i (processing the i-th highest digit),
    // the remaining suffixes are those that start at positions corresponding to the remaining digits.
    
    // Let's say we have digits d0, d1, ..., d_{n-1} where d0 is the highest.
    // At step 0, we check all suffixes: [d0, d1, ..., d_{n-1}], [d1