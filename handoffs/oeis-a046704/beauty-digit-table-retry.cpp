uint32_t digit_sum_table(uint64_t x, uint32_t block, const std::vector<uint16_t>& table) {
    uint32_t sum = 0;
    while (x != 0) {
        uint64_t remainder = x % block;
        sum += table[remainder];
        x /= block;
    }
    return sum;
}
