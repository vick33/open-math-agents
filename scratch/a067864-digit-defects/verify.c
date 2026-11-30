/* Independent reproduction. Build with cc -O3 -std=c11 Digit6Verify.c -o verify.
   A base-10^9 expansion advances by nine exponents at once. Three unlinked
   products yield the next three eligible powers. Good for any positive limit. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define RADIX UINT32_C(1000000000)
static unsigned char triple_sum[1000];
static uint32_t limb_sum(uint32_t x) {
    return triple_sum[x % 1000] + triple_sum[x / 1000 % 1000] + triple_sum[x / 1000000];
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    char *end;
    unsigned long requested = strtoul(argv[1], &end, 10);
    if (*end || requested < 1 || requested > 100000000) return 2;
    uint32_t limit=(uint32_t)requested;
    for (unsigned i=0; i<1000; ++i) triple_sum[i]=i%10+i/10%10+i/100;
    size_t cap=limit/9+4, n=1;
    uint32_t *digits=calloc(cap,sizeof(*digits));
    if (!digits) return 1;
    digits[0]=1;
    uint64_t digest=0;
    puts("k=1 sum=6");
    for (uint32_t start=0; start+3<=limit; start+=9) {
        uint64_t c3=0, c6=0, c9=0;
        uint64_t sums[3]={0,0,0};
        for (size_t j=0;j<n;++j) {
            uint64_t src=digits[j];
            uint64_t v3=src*216+c3, v6=src*46656+c6, v9=src*10077696+c9;
            c3=v3/RADIX; c6=v6/RADIX; c9=v9/RADIX;
            sums[0]+=limb_sum((uint32_t)(v3%RADIX));
            sums[1]+=limb_sum((uint32_t)(v6%RADIX));
            digits[j]=(uint32_t)(v9%RADIX);
            sums[2]+=limb_sum(digits[j]);
        }
        sums[0]+=limb_sum((uint32_t)c3);
        sums[1]+=limb_sum((uint32_t)c6);
        sums[2]+=limb_sum((uint32_t)c9);
        if (c9) {
            if (n>=cap) return 3;
            digits[n++]=(uint32_t)c9;
        }
        for (unsigned j=0;j<3;++j) {
            uint32_t k=start+3+3*j;
            if (k>limit) break;
            if (sums[j]%k==0) printf("k=%" PRIu32 " sum=%" PRIu64 "\n",k,sums[j]);
            digest+=k*sums[j];
        }
    }
    printf("limit=%" PRIu32 " checksum-mod-2^64=%" PRIu64 "\n",limit,digest);
    free(digits);
    return 0;
}

