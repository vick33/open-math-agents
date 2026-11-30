/* Standalone verifier for the finite arithmetic check accompanying A359504.
   Compile with cc -O3 -std=c11 verify-a359504.c -o verify-a359504. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { limit = 100000000, max_multiplier = 256 };
static int divisors[40000];
static int count_divisors;

/* All factors removed here are below p since k < p. The remaining factor
   is 1 or prime. Together these two tests establish the complete witness. */
static int qualifies(int p, int k) {
    int64_t n = (int64_t)p * k - 1;
    for (int i = 0; i < count_divisors; ++i) {
        int d = divisors[i];
        if ((int64_t)d * d > n) break;
        if (n % d == 0) {
            n /= d;
            if (n % d == 0) return 0;
        }
    }
    return n < p;
}

int main(void) {
    unsigned char *composite = calloc((size_t)limit + 1, 1);
    if (!composite) return 2;
    for (int d = 2; (int64_t)d * d <= limit; ++d) {
        if (composite[d]) continue;
        for (int j = d * d; j <= limit; j += d) composite[j] = 1;
    }
    for (int d = 2; (int64_t)d * d <= (int64_t)limit * max_multiplier; ++d) {
        if (!composite[d]) {
            if (count_divisors >= (int)(sizeof divisors / sizeof *divisors)) return 3;
            divisors[count_divisors++] = d;
        }
    }
    int histogram[max_multiplier + 1] = {0};
    int largest = 0, tested = 0;
    int64_t sum = 0;
    for (int p = 11; p <= limit; ++p) {
        if (composite[p]) continue;
        int k = 1;
        while (k <= max_multiplier && k < p && !qualifies(p, k)) ++k;
        if (k > max_multiplier || k >= p) {
            printf("unresolved %d\n", p);
            return 1;
        }
        if (k > largest) {
            largest = k;
            printf("record %d %d %lld\n", p, k, (long long)p * k - 1);
        }
        ++tested;
        ++histogram[k];
        sum += k;
    }
    printf("primes %d limit %d largest_multiplier %d sum_of_least_multipliers %lld\n",
           tested, limit, largest, (long long)sum);
    for (int k = 1; k <= largest; ++k)
        if (histogram[k]) printf("%d %d\n", k, histogram[k]);
    free(composite);
    return 0;
}
