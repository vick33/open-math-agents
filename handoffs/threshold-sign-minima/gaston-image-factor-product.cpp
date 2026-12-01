void factor_stats(uint64_t lo, uint64_t hi, const std::vector<unsigned>& primes,
                  std::vector<uint8_t>& distinct, std::vector<uint8_t>& multiplicity) {
    const uint64_t n = hi - lo + 1;
    distinct.assign(n, 0);
    multiplicity.assign(n, 0);
    std::vector<uint64_t> factored(n, 1);

    for (unsigned p : primes) {
        uint64_t pp = static_cast<uint64_t>(p) * static_cast<uint64_t>(p);
        if (pp > hi) break;

        uint64_t q = p;
        while (q <= hi) {
            uint64_t first = ((lo + q - 1) / q) * q;
            for (uint64_t x = first; x <= hi; x += q) {
                uint64_t idx = x - lo;
                multiplicity[idx] += 1;
                factored[idx] *= p;
                if (q == p) {
                    distinct[idx] += 1;
                }
            }
            if (q > hi / p) break;
            q *= p;
        }
    }

    for (uint64_t i = 0; i < n; ++i) {
        uint64_t x = lo + i;
        if (factored[i] < x) {
            distinct[i] += 1;
            multiplicity[i] += 1;
        }
    }
}
