#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>
#include <omp.h>
#ifdef DIRECT_ENDPOINT
#include "beauty-prime-block-retry.cpp"
#else
#include "gaston-prime-suffix-retry.cpp"
#endif
using U=uint64_t;
struct Record { U count=0, p=0, q=0, localEndRank=0; };
struct Block { U primes=0; std::vector<Record> widths; std::vector<U> eightEndpoints; };
static bool squarefree_small(U x) {
    for(U p=2;p*p<=x;++p) if(x%(p*p)==0) return false;
    return true;
}
static U first_multiple(U lo,U step) {return ((lo+step-1)/step)*step;}
static std::vector<unsigned> small_primes(U hi) {
    unsigned max=1;
    while(U(max+1)*(max+1)<=hi)++max;
    std::vector<bool> live(max+1,true);std::vector<unsigned> out;
    for(unsigned i=2;i<=max;++i) if(live[i]){
        out.push_back(i);
        for(U j=U(i)*i;j<=max;j+=i)live[j]=false;
    }
    return out;
}
static Block compute(U start,U end,const std::vector<unsigned>& factors,U halo) {
    U lo=start>halo+2?start-halo:2;
    std::vector<uint8_t> primesMask(end-lo+1,1), good(end-lo+1,1);
    for(unsigned p:factors) {
        U sq=U(p)*p;if(sq>end)break;
        for(U j=std::max(sq,first_multiple(lo,p));j<=end;j+=p)primesMask[j-lo]=0;
#ifndef DIRECT_ENDPOINT
        if(p>2) for(U j=first_multiple(lo,sq);j<=end;j+=sq)good[j-lo]=0;
#endif
    }
    for(U j=first_multiple(lo,2);j<=end;j+=2)good[j-lo]=0;
#ifdef DIRECT_ENDPOINT
    for(U d=3;d*d<=end;d+=2){
        U sq=d*d;
        for(U j=first_multiple(lo,sq);j<=end;j+=sq)good[j-lo]=0;
    }
#endif
    std::vector<U> primes;
    for(size_t j=0;j<primesMask.size();++j)if(primesMask[j])primes.push_back(lo+j);
    std::vector<unsigned> lens;
    window_lengths(primes,lo,good,lens);
    if(lens.size()!=primes.size())throw std::runtime_error("length array");
    Block b;
    for(size_t i=0;i<primes.size();++i) {
        if(primes[i]<start)continue;
        unsigned len=lens[i];
        if(len>i+1)throw std::runtime_error("invalid window");
        if(lo>2 && len==i+1)return compute(start,end,factors,2*halo);
        if(end<=20000){
            unsigned direct=0;
            for(size_t t=i+1;t>0;--t){
                bool ok=true;
                for(size_t k=t-1; k<=i && ok; ++k)ok=squarefree_small(primes[t-1]+primes[k]);
                if(!ok)break;
                ++direct;
            }
            if(direct!=len)throw std::runtime_error("trial division mismatch");
        }
        ++b.primes;
        if(b.widths.size()<=len)b.widths.resize(len+1);
        for(unsigned k=1;k<=len;++k){
            auto& rec=b.widths[k];
            if(!rec.count){
                rec.p=primes[i+1-k];rec.q=primes[i];rec.localEndRank=b.primes;
            }
            ++rec.count;
        }
        if(len>=8 && b.eightEndpoints.size()<40)b.eightEndpoints.push_back(b.primes);
    }
    return b;
}
int main(int argc,char** argv){
    if(argc!=2)return 2;
    U limit=std::stoull(argv[1]);if(limit<2 || limit>1000000000000ULL)return 2;
#ifdef DIRECT_ENDPOINT
    const U chunk=3100000;
#else
    const U chunk=4194304;
#endif
    auto factors=small_primes(limit);
    std::vector<Block> blocks((limit-2)/chunk+1);
    #pragma omp parallel for schedule(dynamic)
    for(size_t i=0;i<blocks.size();++i){
        U start=2+i*chunk;
        blocks[i]=compute(start,std::min(limit,start+chunk-1),factors,4096);
    }
    U rank=0;
    std::vector<Record> hist;
    std::vector<U> first;
    for(const Block& b:blocks){
        if(hist.size()<b.widths.size())hist.resize(b.widths.size());
        for(size_t k=1;k<b.widths.size();++k)if(b.widths[k].count){
            auto& h=hist[k];const auto& r=b.widths[k];
            if(!h.count){h=r;h.localEndRank=rank+r.localEndRank;h.count=0;}
            h.count+=r.count;
        }
        for(U n:b.eightEndpoints)if(first.size()<40)first.push_back(rank+n-7);
        rank+=b.primes;
    }
    std::cout<<"prime_limit "<<limit<<" prime_count "<<rank<<"\n";
    for(size_t k=1;k<hist.size();++k){
        auto h=hist[k];
        std::cout<<"width "<<k<<" count "<<h.count<<" first_index "<<h.localEndRank-k+1
                 <<" first_prime "<<h.p<<" last_prime "<<h.q<<"\n";
    }
    std::cout<<"first_eight_indices";
    for(U n:first)std::cout<<" "<<n;
    std::cout<<std::endl;
}

