unsigned wedge_low(uint64_t n) {
    unsigned mask = 0xF;
    int D = 0, E = 0;
    while (n > 0 && mask != 0) {
        uint64_t d = n % 10;
        n /= 10;
        if (d == 1) D += 1;
        else if (d == 2) D -= 1;
        else if (d == 3) E += 1;
        else if (d == 4) E -= 1;
        
        // Check condition for each slope
        // Slope 1/2: (1/2)*D >= abs(E) and D >= 0 => D >= 2*abs(E)
        if (mask & 1) {
            if (D < 0 || D < 2 * (E >= 0 ? E : -E)) mask &= ~1;
        }
        // Slope 1: D >= abs(E) and D >= 0
        if (mask & 2) {
            if (D < 0 || D < (E >= 0 ? E : -E)) mask &= ~2;
        }
        // Slope 2: 2*D >= abs(E) and D >= 0
        if (mask & 4) {
            if (D < 0 || 2 * D < (E >= 0 ? E : -E)) mask &= ~4;
        }
        // Slope sqrt(2): 2*D*D >= E*E and D >= 0
        if (mask & 8) {
            if (D < 0 || 2LL * D * D < 1LL * E * E) mask &= ~8;
        }
    }
    return mask;
}
