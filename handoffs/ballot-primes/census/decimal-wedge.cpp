#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <omp.h>
#include "gaston-prime-interval-retry.cpp"
#include "gaston-segment-sieve.cpp"
#include "gaston-decimal-wedge.cpp"
#include "wedge-reverse.cpp"
using U=uint64_t;
using Counts=std::array<std::array<U,10>,4>;
unsigned oracle(U n) {
    unsigned mask=15;
    for(U ten=10;n;ten*=10) {
        U x=n%ten;
        std::array<int,10> digits{};
        while(x){++digits[x%10];x/=10;}
        int d=digits[1]-digits[2], e=std::abs(digits[3]-digits[4]);
        unsigned h=(d>=2*e) | ((d>=e)<<1) | ((2*d>=e)<<2) | ((d>=0&&2*d*d>=e*e)<<3);
        mask &= h;
        if(ten>n)break;
    }
    return mask;
}
void record(Counts& c,U p,unsigned h){for(int i=0;i<4;i++)if(h&(1u<<i))++c[i][p%10];}
void add(Counts& left,const Counts& right){for(int i=0;i<4;i++)for(int j=0;j<10;j++)left[i][j]+=right[i][j];}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    U limit=std::stoull(argv[1]);bool low=std::stoi(argv[2]);
    for(U k=1;k<=250000;k++){U n=k<=125000?k:(k*999983ULL*153u)%1000000000000ULL+1;
        if(wedge_low(n)!=oracle(n)||wedge_high(n)!=oracle(n)){std::cerr<<"predicate mismatch "<<n<<std::endl;return 3;}}
    std::vector<unsigned> primes={2},odd;
    for(unsigned p=3;U(p)*p<=limit;p+=2){bool ok=true;for(unsigned q:primes){if(U(q)*q>p)break;if(p%q==0){ok=false;break;}}if(ok){primes.push_back(p);odd.push_back(p);}}
    Counts totals{};U pi=0,start=2;
    for(U cut=10;cut<=limit;cut*=10){
        constexpr U block=1<<20;
        #pragma omp parallel
        {
            Counts c{};U pcount=0;
            #pragma omp for schedule(dynamic)
            for(U lo=start;lo<=cut;lo+=block){
                U hi=std::min(cut,lo+block-1);
                if(low){for(U p:prime_interval(lo,hi,odd)){++pcount;record(c,p,wedge_low(p));}}
                else{std::vector<uint8_t> v;sieve_segment(lo,hi+1,primes,v);for(size_t i=0;i<v.size();i++)if(v[i]){++pcount;record(c,lo+i,wedge_high(lo+i));}}
            }
            #pragma omp critical
            {pi+=pcount;add(totals,c);}
        }
        std::cout<<cut<<" "<<pi;
        for(int i=0;i<4;i++){U sum=0;for(U c:totals[i])sum+=c;std::cout<<" "<<sum;for(U c:totals[i])std::cout<<":"<<c;}
        std::cout<<std::endl;start=cut+1;
    }
}
