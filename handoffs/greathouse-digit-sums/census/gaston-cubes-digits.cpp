#include <cstdint>
#include <array>
#include <mutex>

pair<int,int> digit_sums(uint64_t n) {
    static std::once_flag flag;
    static std::array<std::pair<int,int>, 10000> table;

    std::call_once(flag, []() {
        for (int i = 0; i < 10000; ++i) {
            int d0 = i % 10;
            int d1 = (i / 10) % 10;
            int d2 = (i / 100) % 10;
            int d3 = (i / 1000) % 10;
            int sum = d0 + d1 + d2 + d3;
            int cube_sum = d0*d0*d0 + d1*d1*d1 + d2*d2*d2 + d3*d3*d3;
            table[i] = {sum, cube_sum};
        }
    });

    int total_sum = 0;
    int total_cube_sum = 0;

    if (n == 0) {
        return {0, 0};
    }

    while (n > 0) {
        int block = n % 10000;
        auto [s, cs] = table[block];
        total_sum += s;
        total_cube_sum += cs;
        n /= 10000;
    }

    return {total_sum, total_cube_sum};
}
