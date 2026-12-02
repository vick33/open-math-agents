#include <cstdint>

uint64_t advance_state(int K, uint64_t packed, int b) {
    uint64_t mask = packed & ((1ULL << (K + 1)) - 1);
    uint64_t suffix = packed >> (K + 1);

    uint64_t newMask = 0;
    for (int l = 0; l < K; ++l) {
        if ((mask >> l) & 1ULL) {
            if (l % 2 == b) {
                newMask |= (1ULL << (l + 1));
            }
        }
    }

    if (newMask == 0) {
        return UINT64_MAX;
    }

    uint64_t tail = (suffix << 1) | (uint64_t)b;

    for (int l = K; l >= 1; --l) {
        if ((newMask >> l) & 1ULL) {
            uint64_t bit = (tail >> (l - 1)) & 1ULL;
            if (bit == (uint64_t)(l % 2)) {
                newMask |= (1ULL << (l - 1));
            }
        }
    }

    int L = 0;
    for (int l = K; l >= 0; --l) {
        if ((newMask >> l) & 1ULL) {
            L = l;
            break;
        }
    }

    uint64_t truncatedTail = tail & ((1ULL << L) - 1);
    return (truncatedTail << (K + 1)) | newMask;
}
