void half_step(const std::vector<uint32_t>& src, int b, std::vector<uint32_t>& dst) {
    dst.clear();
    for (uint32_t q : src) {
        uint32_t shifted = (q << 1) | static_cast<uint32_t>(b);
        dst.push_back(shifted);
        if (q >= 2) {
            int len = 31 - __builtin_clz(q);
            uint32_t head = 1u << (len - 1);
            if (((q & head) != 0) == (b != 0)) {
                dst.push_back(head | (q & (head - 1)));
            }
        }
    }
    std::sort(dst.begin(), dst.end());
    dst.erase(std::unique(dst.begin(), dst.end()), dst.end());
}
