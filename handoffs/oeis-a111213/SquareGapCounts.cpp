#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
#include <omp.h>
#include "gaston-segment-sieve.cpp"
using U=uint64_t;
struct Counts{U primes=0;std::array<U,4> quartile{};};
int main(){
    const U cut[]={10000,100000,1000000,10000000,100000000,1000000000,10000000000ULL};
    constexpr unsigned end=200003;
    std::vector<uint8_t> small(end+1,1);small[0]=small[1]=0;
    for(unsigned i=2;i*i<=end;++i)if(small[i])for(unsigned j=i*i;j<=end;j+=i)small[j]=0;
    std::vector<uint32_t> primes;for(unsigned i=2;i<=end;++i)if(small[i])primes.push_back(i);
    std::array<Counts,7> total{};
    constexpr U chunk=1<<18;
    #pragma omp parallel
    {
        std::array<Counts,7> local{};std::vector<uint8_t> sieve;
        #pragma omp for schedule(dynamic,8)
        for(int64_t seg=0;seg<=int64_t(cut[6]/chunk);++seg){
            U lo=U(seg)*chunk,hi=std::min(lo+chunk,cut[6]+1);
            sieve_segment(lo,hi,primes,sieve);
            unsigned k=unsigned(std::sqrt(static_cast<double>(lo)));
            while(U(k+1)*(k+1)<=lo)++k;while(U(k)*k>lo)--k;
            size_t b=std::lower_bound(cut,cut+7,lo)-cut;
            unsigned q=0;
            for(U x=lo;x<hi;++x){
                if(!sieve[x-lo])continue;
                while(x>cut[b])++b;
                ++local[b].primes;
                while(U(k+1)*(k+1)<=x){++k;q=0;}
                if(!small[2*k+1])continue;
                while(q<3 && U(4*k+q+1)*(4*k+q+1)<=16*x)++q;
                ++local[b].quartile[q];
            }
        }
        #pragma omp critical
        {for(unsigned b=0;b<7;++b){total[b].primes+=local[b].primes;for(unsigned q=0;q<4;++q)total[b].quartile[q]+=local[b].quartile[q];}}
    }
    for(unsigned b=0;b<7;++b){
        if(b){total[b].primes+=total[b-1].primes;for(unsigned q=0;q<4;++q)total[b].quartile[q]+=total[b-1].quartile[q];}
        std::cout<<cut[b]<<' '<<total[b].primes;for(U c:total[b].quartile)std::cout<<' '<<c;std::cout<<'\n';
    }
}
