int greedy_cuts(const std::vector<uint64_t>& primes, bool strict) {
    int cuts = 0;
    for (size_t i = 0; i + 2 < primes.size(); ) {
        uint64_t a = primes[i + 1] - primes[i];
        uint64_t b = primes[i + 2] - primes[i + 1];
        if (strict ? a >= b : a > b) {
            ++cuts;
            i += 2;
        } else {
            ++i;
        }
    }
    return cuts;
}
