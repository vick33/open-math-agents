#include <cstdint>
#include <vector>

void reverse_column(uint32_t q, const std::vector<std::vector<uint32_t>>& prev, std::vector<uint32_t>& out) {
    out.clear();
    if (q == 0) return;

    // marker = largest power of two <= q
    uint32_t marker = 1u << (31 - __builtin_clz(q));

    // Stream A: only if q > 1
    // A: (2*u + (q&1)) for u in prev[q>>1], skip out-of-range
    const std::vector<uint32_t>* A = nullptr;
    uint32_t a_bit = q & 1u;
    if (q > 1) {
        uint32_t idx_a = q >> 1;
        if (idx_a < prev.size()) {
            A = &prev[idx_a];
        }
    }

    // Streams B_0 and B_1
    // predecessor index = q + (1+b)*marker, use 64-bit
    const std::vector<uint32_t>* B0 = nullptr;
    const std::vector<uint32_t>* B1 = nullptr;
    {
        uint64_t idx0 = (uint64_t)q + (uint64_t)(1) * marker;
        if (idx0 < (uint64_t)prev.size()) {
            B0 = &prev[idx0];
        }
        uint64_t idx1 = (uint64_t)q + (uint64_t)(2) * marker;
        if (idx1 < (uint64_t)prev.size()) {
            B1 = &prev[idx1];
        }
    }

    // Three cursors
    size_t ca = 0, cb0 = 0, cb1 = 0;
    bool hasA = (A != nullptr);
    bool hasB0 = (B0 != nullptr);
    bool hasB1 = (B1 != nullptr);

    auto getA = [&]() -> uint32_t {
        return 2u * (*A)[ca] + a_bit;
    };
    auto getB0 = [&]() -> uint32_t {
        return 2u * (*B0)[cb0] + 0u;
    };
    auto getB1 = [&]() -> uint32_t {
        return 2u * (*B1)[cb1] + 1u;
    };

    while (true) {
        uint32_t min_val = UINT32_MAX;
        bool a_active = hasA && ca < A->size();
        bool b0_active = hasB0 && cb0 < B0->size();
        bool b1_active = hasB1 && cb1 < B1->size();

        if (!a_active && !b0_active && !b1_active) break;

        if (a_active) {
            uint32_t v = getA();
            if (v < min_val) min_val = v;
        }
        if (b0_active) {
            uint32_t v = getB0();
            if (v < min_val) min_val = v;
        }
        if (b1_active) {
            uint32_t v = getB1();
            if (v < min_val) min_val = v;
        }

        out.push_back(min_val);

        // Advance every stream carrying that minimum
        if (a_active && getA() == min_val) ca++;
        if (b0_active && getB0() == min_val) cb0++;
        if (b1_active && getB1() == min_val) cb1++;
    }
}
