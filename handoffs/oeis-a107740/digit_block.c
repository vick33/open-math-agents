/* Checked upper bounds for the 100-point Fourier blocks. The caller supplies
   certified integer approximations to 6400-th roots of unity at scale 10^6. */
#ifdef NO_SYSTEM_HEADERS
typedef __UINT64_TYPE__ uint64_t;
typedef __INT64_TYPE__ int64_t;
typedef __INT32_TYPE__ int32_t;
extern double sqrt(double);
#else
#include <stdint.h>
#include <math.h>
#endif

/* Floating point supplies only a starting guess. The two integer comparisons
   determine the certified upper square root. */
static uint64_t upper_norm(int64_t x, int64_t y) {
    uint64_t n = (uint64_t)(x*x) + (uint64_t)(y*y);
    uint64_t a = (uint64_t)sqrt((double)n);
    while (a*a < n) ++a;
    while (a && (a-1)*(a-1) >= n) --a;
    return a;
}

/* Return the maximum, over h, of the sum of the two separate mesh maxima of
   the unnormalized Fourier L1 norms,
   in units of 10^-6 (divide by 100*10^6 for the normalized block constant). */
uint64_t verify_blocks(const int32_t* cs, const int32_t* sn, int32_t* arg) {
    const int S = 1000000, D = 100, grid = 64, order = 6400;
    uint64_t max_sum = 0;
    uint64_t maxima[101][2] = {{0}};
    for (int th=0; th<grid; ++th) {
        for (int h=0; h<=D; ++h) {
            /* For each output frequency, split at the two possible borrows:
               from units (low) and from the entire two-digit block (top). */
            int64_t ar[100][2][2]={0}, ai[100][2][2]={0};
            for (int r=0; r<D; ++r) {
                for (int u=0; u<D; ++u) {
                    int j = (order-(grid*r+th)*u%order)%order;
                    int top = u<h, low = u%10<h%10;
                    ar[r][top][low] += cs[j];
                    ai[r][top][low] += sn[j];
                }
            }
            for (int tau=0; tau<grid; ++tau) {
                uint64_t total[2] = {0,0};
                int idx=(order-D*tau)%order;
                int64_t c=cs[idx], s=sn[idx];
                for(int r=0;r<D;r++) {
                    for(int b=0;b<2;b++) {
                        int64_t x = ar[r][b][0] +
                            (c*ar[r][b][1] - s*ai[r][b][1])/S;
                        int64_t y = ai[r][b][0] +
                            (s*ar[r][b][1] + c*ai[r][b][1])/S;
                        total[b] += upper_norm(x,y);
                    }
                }
                for (int b=0;b<2;b++) if (total[b]>maxima[h][b]) maxima[h][b]=total[b];
            }
        }
    }
    for (int h=0;h<=D;h++) {
        uint64_t v = maxima[h][0]+maxima[h][1];
        if (v>max_sum) { max_sum=v; arg[0]=h; }
    }
    return max_sum;
}
