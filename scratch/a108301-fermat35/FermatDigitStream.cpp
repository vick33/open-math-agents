// Exact streamed decimal conversion of 2^(2^n)+1 using GMP.
#include <gmpxx.h>

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using U64 = std::uint64_t;
static constexpr std::array<U64, 2> moduli{1000000007, 1000000009};
static constexpr std::size_t sample_digits = 32;

static U64 powmod(U64 b, U64 e, U64 modulus) {
    U64 ans = 1;
    while (e != 0) {
        if (e & 1) ans = ans * b % modulus;
        e >>= 1;
        b = b * b % modulus;
    }
    return ans;
}

struct Scan {
    U64 count = 0;
    std::array<U64, 10> histogram{};
    std::array<U64, 2> remainders{};
    std::string leading;
    std::string trailing;

    void zeros(U64 width) {
        if (width == 0) return;
        count += width;
        histogram[0] += width;
        for (std::size_t i = 0; i < moduli.size(); ++i)
            remainders[i] = remainders[i] * powmod(10, width, moduli[i]) % moduli[i];
        if (leading.size() < sample_digits)
            leading.append(std::min<U64>(width, sample_digits - leading.size()), '0');
        trailing.append(std::min<U64>(width, sample_digits), '0');
        if (trailing.size() > sample_digits) trailing.erase(0, trailing.size() - sample_digits);
    }

    void digits(const char *text, std::size_t size) {
        count += size;
        if (leading.size() < sample_digits)
            leading.append(text, std::min(size, sample_digits - leading.size()));
        if (size >= sample_digits) trailing.assign(text + size - sample_digits, sample_digits);
        else {
            trailing.append(text, size);
            if (trailing.size() > sample_digits) trailing.erase(0, trailing.size() - sample_digits);
        }
        U64 value = 0;
        U64 ten = 1;
        unsigned length = 0;
        for (std::size_t i = 0; i < size; ++i) {
            unsigned d = static_cast<unsigned>(text[i] - '0');
            if (d >= 10) throw std::runtime_error("nondecimal GMP output");
            ++histogram[d];
            value = value * 10 + d;
            ten *= 10;
            if (++length == 9) {
                for (std::size_t j = 0; j < moduli.size(); ++j)
                    remainders[j] = (remainders[j] * 1000000000 + value) % moduli[j];
                value = 0;
                ten = 1;
                length = 0;
            }
        }
        if (length)
            for (std::size_t j = 0; j < moduli.size(); ++j)
                remainders[j] = (remainders[j] * ten + value) % moduli[j];
    }

    U64 sum() const {
        U64 answer = 0;
        for (std::size_t i = 0; i < histogram.size(); ++i) answer += i * histogram[i];
        return answer;
    }
};

class DecimalTree {
    U64 leaf_width;
    std::vector<mpz_class> radices;
    std::vector<char> buffer;

    void emit(mpz_class value, unsigned depth, bool padded, Scan &scan) {
        const U64 width = leaf_width << depth;
        if (padded && value == 0) {
            scan.zeros(width);
            return;
        }
        if (depth == 0) {
            if (mpz_sizeinbase(value.get_mpz_t(), 10) > buffer.size() - 2)
                throw std::runtime_error("decimal leaf exceeds its buffer");
            mpz_get_str(buffer.data(), 10, value.get_mpz_t());
            const std::size_t size = std::strlen(buffer.data());
            if (padded) {
                if (size > width) throw std::runtime_error("leaf exceeds padded width");
                scan.zeros(width - size);
            }
            scan.digits(buffer.data(), size);
            return;
        }
        mpz_class high, low;
        mpz_tdiv_qr(high.get_mpz_t(), low.get_mpz_t(), value.get_mpz_t(),
                    radices[depth - 1].get_mpz_t());
        value = mpz_class();
        if (high == 0 && !padded) {
            emit(std::move(low), depth - 1, false, scan);
        } else {
            emit(std::move(high), depth - 1, padded, scan);
            emit(std::move(low), depth - 1, true, scan);
        }
    }

public:
    explicit DecimalTree(U64 width) : leaf_width(width), buffer(width + 3) {}

    Scan run(mpz_class value) {
        const U64 budget = mpz_sizeinbase(value.get_mpz_t(), 10);
        unsigned depth = 0;
        for (U64 width = leaf_width; width < budget; width *= 2) {
            if (width > std::numeric_limits<U64>::max() / 2)
                throw std::runtime_error("decimal budget overflow");
            ++depth;
        }
        if (depth != 0) {
            radices.resize(depth);
            mpz_ui_pow_ui(radices[0].get_mpz_t(), 10, leaf_width);
            for (unsigned i = 1; i < depth; ++i)
                mpz_mul(radices[i].get_mpz_t(), radices[i - 1].get_mpz_t(),
                        radices[i - 1].get_mpz_t());
        }
        Scan scan;
        emit(std::move(value), depth, false, scan);
        if (scan.count != budget && scan.count + 1 != budget)
            throw std::runtime_error("unexpected total decimal width");
        return scan;
    }
};

static U64 least_factor(U64 n) {
    if (n < 2) return n;
    if (n % 2 == 0) return 2;
    for (U64 p = 3; p <= n / p; p += 2)
        if (n % p == 0) return p;
    return n;
}

int main(int argc, char **argv) {
    try {
        if (argc < 2 || argc > 3) throw std::runtime_error("usage: fermat-digit-stream n [leaf-width]");
        const unsigned n = std::stoul(argv[1]);
        const U64 block = argc == 3 ? std::stoull(argv[2]) : 8000000;
        if (n >= std::numeric_limits<mp_bitcnt_t>::digits || block == 0 ||
            block > std::numeric_limits<unsigned long>::max())
            throw std::runtime_error("arguments outside supported integer range");
        const auto start = std::chrono::steady_clock::now();
        const mp_bitcnt_t exponent = mp_bitcnt_t{1} << n;
        mpz_class number = 1;
        mpz_setbit(number.get_mpz_t(), exponent);
        Scan answer = DecimalTree(block).run(std::move(number));
        const U64 sum = answer.sum();
        if (sum % 9 != (powmod(2, exponent, 9) + 1) % 9)
            throw std::runtime_error("digit sum modulo nine disagrees");
        for (std::size_t i = 0; i < moduli.size(); ++i)
            if (answer.remainders[i] != (powmod(2, exponent, moduli[i]) + 1) % moduli[i])
                throw std::runtime_error("streamed numeral disagrees with binary residue");
        const U64 factor = least_factor(sum);
        const std::chrono::duration<double> elapsed = std::chrono::steady_clock::now() - start;
        std::cout << "{\"n\":" << n << ",\"leaf_width\":" << block
                  << ",\"digits\":" << answer.count << ",\"digit_sum\":" << sum
                  << ",\"prime\":" << (factor == sum && sum > 1 ? "true" : "false")
                  << ",\"least_factor\":" << factor
                  << ",\"leading\":\"" << answer.leading << "\",\"trailing\":\"" << answer.trailing
                  << "\",\"histogram\":[";
        for (std::size_t i = 0; i < answer.histogram.size(); ++i)
            std::cout << (i ? "," : "") << answer.histogram[i];
        std::cout << "],\"residues\":{\"1000000007\":" << answer.remainders[0]
                  << ",\"1000000009\":" << answer.remainders[1]
                  << "},\"seconds\":" << elapsed.count() << "}\n";
    } catch (const std::exception &error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}

