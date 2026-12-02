#include <cstdint>

bool locally_powerful(uint64_t n, uint64_t g) {
    if (n == 1) return true;
    
    uint64_t temp_n = n;
    
    // Check small primes via trial division
    // We need to find all prime factors of n with exponent exactly 1
    // and verify they also divide g.
    
    // Handle factor 2
    if (temp_n % 2 == 0) {
        int count = 0;
        while (temp_n % 2 == 0) {
            count++;
            temp_n /= 2;
        }
        if (count == 1) {
            // Prime 2 divides n with exponent 1, must divide g
            if (g % 2 != 0) return false;
        }
    }
    
    // Handle odd factors
    for (uint64_t p = 3; p * p <= temp_n; p += 2) {
        if (temp_n % p == 0) {
            int count = 0;
            while (temp_n % p == 0) {
                count++;
                temp_n /= p;
            }
            if (count == 1) {
                // Prime p divides n with exponent 1, must divide g
                if (g % p != 0) return false;
            }
        }
    }
    
    // If temp_n > 1, then temp_n is a prime factor of n
    if (temp_n > 1) {
        // This prime appears with exponent 1 (since we've divided out all smaller factors)
        // Must divide g
        if (g % temp_n != 0) return false;
    }
    
    return true;
}
