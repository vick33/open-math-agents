#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>
#include "gaston-hankel-bm-fixed.cpp"

template<uint32_t P>
static uint32_t det_hankel(const std::vector<uint8_t>& s, uint32_t n) {
    std::vector<uint32_t> a(n*n);
    for (uint32_t i=0;i<n;++i) for(uint32_t j=0;j<n;++j) a[i*n+j]=s[i+j];
    uint32_t det=1;
    for(uint32_t k=0;k<n;++k) {
        uint32_t h=k; while(h<n && a[h*n+k]==0) ++h;
        if(h==n) return 0;
        if(h!=k) {for(uint32_t j=k;j<n;++j)std::swap(a[k*n+j],a[h*n+j]);det=P-det;}
        uint32_t pivot=a[k*n+k]; det=uint64_t(det)*pivot%P;
        uint32_t inv=1, base=pivot, e=P-2;
        while(e){if(e&1) inv=uint64_t(inv)*base%P; base=uint64_t(base)*base%P;e>>=1;}
        for(uint32_t i=k+1;i<n;++i) if(a[i*n+k]) {
            uint32_t fac=uint64_t(a[i*n+k])*inv%P;
            for(uint32_t j=k+1;j<n;++j){
                uint32_t sub=uint64_t(fac)*a[k*n+j]%P;
                a[i*n+j]=a[i*n+j]>=sub ? a[i*n+j]-sub : a[i*n+j]+P-sub;
            }
        }
    }
    return det;
}

template<uint32_t P>
void oracle(const std::vector<uint8_t>& s, uint32_t nmax) {
    auto good=hankel_normals<P>(s);
    for(uint32_t n=1;n<=nmax;++n){
        bool expected = det_hankel<P>(s,n)!=0;
        if(expected!=std::binary_search(good.begin(),good.end(),n))
          throw std::runtime_error("BM disagrees with modular row elimination for n="+std::to_string(n));
    }
}

std::vector<uint8_t> primes(uint32_t n){
    std::vector<uint8_t> prime(4ull*n+5,1);
    prime[0]=prime[1]=0;
    for(uint32_t i=2;uint64_t(i)*i<prime.size();++i) if(prime[i])
        for(uint64_t j=uint64_t(i)*i;j<prime.size();j+=i) prime[j]=0;
    std::vector<uint8_t> s(2*n);
    for(uint32_t i=0;i<s.size();++i)s[i]=prime[2*i+3];
    return s;
}

template<uint32_t P> void report(uint32_t n){
    auto s=primes(n);
    auto good=hankel_normals<P>(s);
    std::cout<<"field "<<P<<"\norder_limit "<<n<<"\nmissing";
    for(uint32_t k=1;k<=n;++k) if(!std::binary_search(good.begin(),good.end(),k)) std::cout<<" "<<k;
    std::cout<<"\n";
}
int main(int argc, char** argv) {
    if(argc==2 && std::string(argv[1])=="test"){
        std::mt19937_64 g(228616);
        for(unsigned j=0;j<320;++j){
            std::vector<uint8_t> s(56);
            for(auto& d:s)d=(g()%(2+(j%8))==0);
            oracle<2>(s,28); oracle<7>(s,28); oracle<998244353>(s,28);
        }
        auto s=primes(250);
        oracle<998244353>(s,250);
        oracle<1000000007>(s,250);
        std::cout<<"validated 320 binary streams in three fields, plus all 250 prime Hankel orders in both large fields\n";
        return 0;
    }
    if(argc!=3)return 2;
    uint32_t n=std::stoul(argv[2]); if(!n||n>250000)return 2;
    if(std::string(argv[1])=="first")report<998244353>(n);
    else if(std::string(argv[1])=="second")report<1000000007>(n);
    else return 2;
}
