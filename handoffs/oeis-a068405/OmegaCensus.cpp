#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
int main() {
    constexpr unsigned top = 100000001;
    std::vector<uint8_t> omega(top+1), sf(top+1, 1);
    for (unsigned p=2;p<=top;++p) {
        if (omega[p]) continue;
        for (unsigned n=p;n<=top;n+=p) ++omega[n];
        uint64_t pp=uint64_t(p)*p;
        if(pp<=top) for(uint64_t n=pp;n<=top;n+=pp) sf[n]=0;
    }
    uint64_t upper=0, both=0, fixed=0, high=0;
    unsigned cutoff=10000;
    for (unsigned n=1;n<top;++n) {
        if (sf[n+1] && omega[n+1]>=2 && omega[n]==omega[n+1]+1) {
            ++upper;
            both+=sf[n];
            fixed+=omega[n+1]==3;
        }
        high+=sf[n+1] && omega[n]>omega[n+1];
        if(n==cutoff){
            std::cout << n << ' ' << upper << ' ' << both << ' ' << fixed << ' ' << high << '\n';
            cutoff*=10;
        }
    }
}
