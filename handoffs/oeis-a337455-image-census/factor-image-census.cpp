#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#include <omp.h>
#ifdef PRODUCT_FORM
#include "gaston-image-factor-product.cpp"
#else
#include "beauty-image-factor-remove.cpp"
#endif
using U=uint64_t;
struct Hist{
    std::array<std::array<U,65>,2> counts{};
    void add(const Hist& x){for(int j=0;j<2;j++)for(int k=0;k<65;k++)counts[j][k]+=x.counts[j][k];}
    void print(U l,U h,const std::string& kind)const{
        for(int j=0;j<2;j++){
            U size=0,moment=0,second=0;
            for(int k=0;k<65;k++){U c=counts[j][k];size+=c;moment+=k*c;second+=k*k*c;}
            assert(size==h-l+1);
            std::cout<<kind<<" "<<(j?"omega":"Omega")<<" "<<l<<" "<<h<<" represented "<<size-counts[j][0]<<" missing "<<counts[j][0]<<" firstMoment "<<moment<<" secondMoment "<<second<<" occupancy";
            for(int k=0;k<65;k++)if(counts[j][k])std::cout<<" "<<k<<"="<<counts[j][k];
            std::cout<<"\n";
        }std::cout.flush();
    }
};
std::vector<unsigned> getPrimes(){
    std::vector<char> mark(1000001);
    std::vector<unsigned> primes;
    for(unsigned p=2;p<mark.size();p++)if(!mark[p]){
        primes.push_back(p);
        if(U(p)*p<mark.size())for(unsigned j=p*p;j<mark.size();j+=p)mark[j]=1;
    }return primes;
}
Hist chunk(U l,U h,const std::vector<unsigned>& primes){
    U a=l>64?l-64:1;
    std::vector<uint8_t> d,m;
    factor_stats(a,h,primes,d,m);
    std::vector<std::array<uint8_t,2>> occ(h-l+1);
    for(U n=a;n<=h;n++){
        U vals[2]={n+m[n-a],n+d[n-a]};
        for(int j=0;j<2;j++)if(l<=vals[j] && vals[j]<=h)++occ[vals[j]-l][j];
    }
    Hist z;
    for(auto g:occ)for(int j=0;j<2;j++)++z.counts[j].at(g[j]);
    return z;
}
std::pair<int,int> trial(U x,const std::vector<unsigned>& primes){
    int d=0,m=0;for(U p:primes){
        if(p*p>x)break;if(x%p)continue;
        d++;do{m++;x/=p;}while(x%p==0);
    }
    return {d+(x>1),m+(x>1)};
}
int main(int argc,char** argv){
    if(argc!=2)return 2;
    auto primes=getPrimes();
    if(std::string(argv[1])=="check"){
        U seed=449211;
        for(int k=0;k<450;k++){
            seed=(1664525*seed+1013904223)&0xffffffffu;
            U l=k<30?1+U(k)*k:1+seed*197%999999999000ull,h=l+(k==0?10000:1+k%110);
            std::vector<uint8_t>d,m;factor_stats(l,h,primes,d,m);
            for(U x=l;x<=h;x++){auto ex=trial(x,primes);assert(d[x-l]==ex.first && m[x-l]==ex.second);}
        }
        for(unsigned l:{1,8,90,93,781,1798,1889}){
            unsigned h=l+139;
            std::vector<std::array<int,2>> occ(h+1);
            for(unsigned n=1;n<=h;n++){auto [d,m]=trial(n,primes);if(n+m<=h)occ[n+m][0]++;if(n+d<=h)occ[n+d][1]++;}
            Hist expect;for(unsigned i=l;i<=h;i++)for(int j=0;j<2;j++)expect.counts[j][occ[i][j]]++;
            assert(chunk(l,h,primes).counts==expect.counts);
        }
        std::cout<<"450 intervals and 7 independent full occupancy windows passed\n";return 0;
    }
    U limit=std::stoull(argv[1]);if(limit<10||limit>1000000000000ull)return 2;
    Hist cumulative;U previous=0;
    for(U next=10;previous<limit;next*=10){
        U end=std::min(next,limit);
        for(unsigned part=0;part<10;part++){
            U l=previous+(end-previous)*part/10+1,h=previous+(end-previous)*(part+1)/10;
            if(l>h)continue;
            Hist seg;constexpr U block=262144;
            int jobs=(h-l+block)/block;
            #pragma omp parallel
            {
                Hist local;
                #pragma omp for schedule(dynamic)
                for(int i=0;i<jobs;i++){U start=l+U(i)*block;local.add(chunk(start,std::min(h,start+block-1),primes));}
                #pragma omp critical
                seg.add(local);
            }
            seg.print(l,h,"window");cumulative.add(seg);
        }
        cumulative.print(1,end,"cumulative");previous=end;
    }
}
