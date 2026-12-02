#include <vector>
#include <cstdint>

std::vector<uint16_t> primitive_square_lattice(unsigned N) {
    std::vector<uint16_t> result(N + 1, 0);
    
    // We need to count ordered positive coprime pairs (x, y) such that x*x + y*y = n
    // for each n from 1 to N.
    // Since we want ordered pairs, (x,y) and (y,x) are distinct unless x=y.
    // Also x >= 1, y >= 1.
    
    // Strategy: iterate over all possible x >= 1, y >= 1 with x*x + y*y <= N
    // For each pair, if gcd(x,y) == 1, increment the count for n = x*x + y*y.
    // Since we want ordered pairs, we can iterate x from 1, and for each x, y from 1.
    // But to avoid double counting or missing, let's think carefully.
    
    // Actually, the problem asks for ordered pairs. So (1,2) and (2,1) are both valid if coprime.
    // (1,1) is valid if coprime (gcd(1,1)=1).
    
    // Efficient approach:
    // Iterate x from 1 while 2*x*x <= N (since y >= x would cover symmetric cases, but we need ordered)
    // Wait, if we iterate all x >= 1 and y >= 1, that's O(N) iterations which might be too slow for N=10^8.
    // Let's reconsider. The number of pairs (x,y) with x^2 + y^2 <= N is approximately pi*N/4, which for N=10^8 is about 7.85*10^7, which is manageable.
    
    // But we need gcd computation. Let's use Euclidean algorithm.
    
    // Let's iterate x from 1 to sqrt(N). For each x, iterate y from 1 to sqrt(N - x*x).
    // This gives us all pairs with x >= 1, y >= 1, x^2 + y^2 <= N.
    // For each such pair, compute n = x*x + y*y. If gcd(x,y) == 1, increment result[n].
    
    // Since we want ordered pairs, we don't need to worry about symmetry; we just count each (x,y) separately.
    
    uint32_t max_x = static_cast<uint32_t>(std::sqrt(static_cast<double>(N)));
    // But we can't use sqrt. Let's find max_x by integer search or just loop.
    // Actually, we can just loop x starting from 1 and break when 2*x*x > N? No, y can be 1.
    // x goes from 1 to floor(sqrt(N-1)) since y >= 1.
    
    // Let's use uint64_t for coordinates to avoid overflow.
    for (uint64_t x = 1; x * x < N; ++x) {
        uint64_t x2 = x * x;
        uint64_t max_y_sq = N - x2;
        // y >= 1, y*y <= max_y_sq
        // Find max_y such that y*y <= max_y_sq
        // We can iterate y from 1 upwards.
        for (uint64_t y = 1; y * y <= max_y_sq; ++y) {
            uint64_t n = x2 + y * y;
            if (n > N) break;
            // Check gcd(x, y) == 1
            uint64_t a = x, b = y;
            while (b != 0) {
                uint64_t t = b;
                b = a % b;
                a = t;
            }
            if (a == 1) {
                // gcd(x, y) == 1
                if (n <= N) {
                    result[n]++;
                }
            }
        }
    }
    
    return result;
}
