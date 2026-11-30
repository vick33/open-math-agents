/* Exact search for OEIS A067864. Build with cc -O3 -std=c11 Digit6Search.c -o digit6.
   The state before summing exponent k consists of all decimal limbs of 6^k.
   Multiply by 216 to advance k by three. For k>=2, 9 divides s(6^k).
   Since s(6^k)<9k, divisibility by k forces 3|k. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BASE UINT32_C(100000000)
#define HALF UINT32_C(10000)
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    char *end;
    unsigned long requested = strtoul(argv[1], &end, 10);
    if (*end || requested < 1 || requested > 100000000) return 2;
    uint32_t limit = (uint32_t)requested;
    size_t capacity = (size_t)limit / 8 + 2;
    uint32_t *limbs = calloc(capacity, sizeof(*limbs));
    if (!limbs) return 1;
    unsigned char sums[HALF] = {0};
    for (unsigned j = 1; j < HALF; ++j) sums[j] = sums[j / 10] + j % 10;
    limbs[0] = 1;
    size_t length = 1;
    uint64_t checksum = 0;
    puts("k=1 sum=6");
    for (uint32_t k = 3; k <= limit; k += 3) {
        uint32_t carry = 0;
        uint64_t sum = 0;
        for (size_t j = 0; j < length; ++j) {
            uint64_t product = (uint64_t)limbs[j] * 216 + carry;
            carry = (uint32_t)(product / BASE);
            uint32_t digit = (uint32_t)(product - (uint64_t)carry * BASE);
            limbs[j] = digit;
            sum += sums[digit / HALF] + sums[digit % HALF];
        }
        if (carry != 0) {
            if (length >= capacity) return 3;
            limbs[length++] = carry;
            sum += sums[carry];
        }
        if (sum == 0 || sum % 9 != 0 || sum >= (uint64_t)9*k) return 4;
        if (sum % k == 0) printf("k=%" PRIu32 " sum=%" PRIu64 "\n", k, sum);
        checksum += sum * k;
        if (k % 99999 == 0) {
            printf("through=%" PRIu32 " checksum-mod-2^64=%" PRIu64 "\n",k,checksum);
            fflush(stdout);
        }
    }
    printf("limit=%" PRIu32 " tested-multiples-of-three=%" PRIu32 " checksum-mod-2^64=%" PRIu64 "\n",
           limit,limit/3,checksum);
    free(limbs);
    return 0;
}

