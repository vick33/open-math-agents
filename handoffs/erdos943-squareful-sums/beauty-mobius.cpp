#include <vector>

std::vector<int> mobius_values(unsigned n) {
    std::vector<int> mu(n + 1, 0);
    std::vector<unsigned> primes;
    std::vector<bool> is_composite(n + 1, false);
    
    if (n >= 1) {
        mu[1] = 1;
    }
    
    for (unsigned i = 2; i <= n; ++i) {
        if (!is_composite[i]) {
            primes.push_back(i);
            mu[i] = -1;
        }
        for (unsigned p : primes) {
            if (i * p > n) break;
            is_composite[i * p] = true;
            if (i % p == 0) {
                mu[i * p] = 0;
                break;
            } else {
                mu[i * p] = -mu[i];
            }
        }
    }
    
    return mu;
}
