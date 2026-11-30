#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <omp.h>
using namespace std;
#include "gaston-segment-sieve.cpp"
#include "beauty-digit-table-retry.cpp"
using Histogram=array<array<array<uint64_t,180>,4>,7>;
int main(int argc,char** argv){
    unsigned long long limit=stoull(argv[1]);int part=stoi(argv[2]),parts=stoi(argv[3]);
    if(limit<2||limit>10000000000ULL||part<0||part>=parts||parts<1)return 2;
    const array<uint32_t,4> bases{2,3,7,10};
    array<uint32_t,4> block;array<vector<uint16_t>,4> tables;
    for(int j=0;j<4;j++){
        unsigned b=bases[j],power=1;while(power<=65536/b)power*=b;
        block[j]=power;tables[j].resize(power);
        for(unsigned v=1;v<power;v++)tables[j][v]=tables[j][v/b]+v%b;
        for(uint64_t x: {0ULL,1ULL,31ULL,100ULL,1234567ULL,9999999999ULL}){
            unsigned direct=0;for(auto u=x;u;u/=b)direct+=u%b;
            if(direct!=digit_sum_table(x,power,tables[j]))return 3;
        }
    }
    vector<uint32_t> primes;
    for(uint32_t x=2;uint64_t(x)*x<=limit;x++){
        bool ok=true;for(auto p:primes){if(uint64_t(p)*p>x)break;if(x%p==0){ok=false;break;}}
        if(ok)primes.push_back(x);
    }
    const array<uint64_t,7> cut{10000ULL,100000ULL,1000000ULL,10000000ULL,100000000ULL,1000000000ULL,10000000000ULL};
    Histogram counts{};
    const uint64_t chunk=1ULL<<19;
    const int64_t chunks=limit/chunk+1;
    #pragma omp parallel
    {
        Histogram local{};vector<uint8_t> sieve;
        #pragma omp for schedule(dynamic,4)
        for(int64_t seg=part;seg<chunks;seg+=parts){
            uint64_t low=uint64_t(seg)*chunk,high=min<uint64_t>(limit+1,low+chunk);
            sieve_segment(low,high,primes,sieve);
            size_t bucket=lower_bound(cut.begin(),cut.end(),low)-cut.begin();
            for(size_t t=0;t<sieve.size();t++){
                if(!sieve[t])continue;
                uint64_t x=low+t;while(x>cut[bucket])++bucket;
                for(int j=0;j<4;j++){
                    unsigned s=digit_sum_table(x,block[j],tables[j]);
                    if(s>=180)abort();
                    local[bucket][j][s]++;
                }
            }
        }
        #pragma omp critical
        {for(int k=0;k<7;k++)for(int j=0;j<4;j++)for(int s=0;s<180;s++)counts[k][j][s]+=local[k][j][s];}
    }
    for(int k=0;k<7;k++)if(cut[k]<=limit)for(int j=0;j<4;j++){
        cout<<cut[k]<<" "<<bases[j];
        for(int s=0;s<180;s++){if(k)counts[k][j][s]+=counts[k-1][j][s];cout<<" "<<counts[k][j][s];}
        cout<<"\n";
    }
}
