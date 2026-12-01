#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <omp.h>
#include "gaston-image-factor-product.cpp"
using U=uint64_t;using I=int64_t;
int main(int argc,char** argv){
    if(argc!=2)return 2;U limit=std::stoull(argv[1]);if(limit<100000||limit>1000000000000ull)return 2;
    std::vector<unsigned>primes;std::vector<char> mark(1000001);
    for(unsigned p=2;p<mark.size();p++)if(!mark[p]){
        primes.push_back(p);if(U(p)*p<mark.size())for(unsigned j=p*p;j<mark.size();j+=p)mark[j]=1;
    }
    std::vector<I> jump(primes.size());I liou=0;U previous=0;
    for(U x=100000;previous<limit;x*=10){
        x=std::min(x,limit);
        constexpr U size=262144;U blocks=(x-previous+size-1)/size;
        unsigned cutoff=std::upper_bound(primes.begin(),primes.end(),unsigned(std::sqrt((long double)x))) -primes.begin();
        #pragma omp parallel
        {
            I ls=0;std::vector<I> delta(primes.size());
            #pragma omp for schedule(dynamic)
            for(U block=0;block<blocks;block++){
                U lo=previous+1+block*size,hi=std::min(x,lo+size-1);
                std::vector<uint8_t>d,m;factor_stats(lo,hi,primes,d,m);
                std::vector<int8_t> sign(hi-lo+1);
                for(size_t i=0;i<sign.size();i++){sign[i]=(m[i]%2)?-1:1;ls+=sign[i];}
                // Keep all prime-cut jumps, including those larger than sqrt(hi), for future checkpoints.
                // For factors above the final domain's sqrt there is never a needed cutoff.
                U globalRoot=std::sqrt((long double)limit);
                for(size_t j=0;j<primes.size() && primes[j]<=globalRoot && primes[j]<=hi;j++){
                    U p=primes[j];
                    for(U v=(lo+p-1)/p*p;v<=hi;v+=p){
                        U f=v/p;bool odd=true;while(f%p==0){odd=!odd;f/=p;}
                        if(odd){auto &s=sign[v-lo];delta[j]-=2*s;s=-s;}
                    }
                }
            }
            #pragma omp critical
            {liou+=ls;for(size_t j=0;j<jump.size();j++)jump[j]+=delta[j];}
        }
        I score=liou,best=score;U smallest=1,largest=1,ties=1;
        for(unsigned j=0;j<cutoff;j++){
            score+=jump[j];U p=primes[j];
            if(score<best){best=score;smallest=largest=p;ties=1;}
            else if(score==best){largest=p;ties++;}
        }
        std::cout<<"x "<<x<<" minimum "<<best<<" first_cut "<<smallest<<" last_cut "<<largest
                 <<" ties "<<ties<<" Lx "<<liou<<std::endl;previous=x;
    }
}
