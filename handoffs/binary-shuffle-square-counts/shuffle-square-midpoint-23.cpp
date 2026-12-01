#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <set>
#include <string>
#include <omp.h>
#include "selected-shuffle-half.cpp"
using std::vector;
unsigned reverse_queue(unsigned q){
    unsigned r=1;
    while(q>1){r=(r<<1)|(q&1);q>>=1;}return r;
}
int main(int argc,char** argv){
    if(argc!=2)return 2;
    const unsigned n=std::stoi(argv[1]);if(n<1||n>23)return 2;
    const unsigned N=1u<<n,words=(N+63)/64;
    vector<vector<unsigned>> sets={{1}};
    for(unsigned t=1;t<=n;t++){
        vector<vector<unsigned>> next(2*sets.size());
        #pragma omp parallel for schedule(static)
        for(size_t i=0;i<sets.size();i++)for(int b=0;b<=1;b++)half_step(sets[i],b,next[2*i+b]);
        sets.swap(next);
    }
    vector<vector<unsigned>> matches(2*N);
    uint64_t memberships=0;
    for(unsigned u=0;u<N;u++)for(unsigned q:sets[u]){
        matches[reverse_queue(q)].push_back(u);++memberships;
    }
    vector<vector<uint64_t>> dense(2*N);
    for(size_t q=1;q<matches.size();q++)if(matches[q].size()>words/2){
        dense[q].resize(words);
        for(unsigned v:matches[q])dense[q][v/64]|=1ull<<(v%64);
    }
    uint64_t sum=0;
    #pragma omp parallel reduction(+:sum)
    {
        vector<uint64_t> row(words);
        #pragma omp for schedule(dynamic,32)
        for(unsigned u=0;u<N/2;u++){
            std::fill(row.begin(),row.end(),0);
            for(unsigned q:sets[u]){
                if(dense[q].empty()){
                    for(unsigned v:matches[q])row[v/64]|=1ull<<(v%64);
                }else{
                    const uint64_t* src=dense[q].data();
                    for(unsigned i=0;i<words;i++)row[i]|=src[i];
                }
            }
            for(uint64_t a:row)sum+=__builtin_popcountll(a);
        }
    }
    std::cout<<"n "<<n<<" square_words "<<2*sum<<" half_queue_memberships "<<memberships<<std::endl;
}
