// Compute counts in F_65521 from two independent state representations.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <stdexcept>
#ifdef ROW_VERSION
#include "gaston-band-row.cpp"
#else
#include "beauty-band-pair.cpp"
#endif
int main(int argc,char** argv){
    if(argc!=4) return 2;
    const int k=std::stoi(argv[1]), terms=std::stoi(argv[2]);
    if(k<1 || k>12 || terms<1) return 2;
    const int lim=1<<k;
    std::vector<int> states, index(lim*lim,-1);
    for(int id=0;id<lim*lim;id++){
#ifdef ROW_VERSION
        if(__builtin_popcount(static_cast<unsigned>(id))!=k) continue;
#else
        int R=id>>k,C=id&(lim-1);
        if(R>C || __builtin_popcount(static_cast<unsigned>(R))!=__builtin_popcount(static_cast<unsigned>(C))) continue;
#endif
        index[id]=states.size(); states.push_back(id);
    }
    std::vector<unsigned> off(1,0), dest;
    for(int id:states){
#ifdef ROW_VERSION
        auto moves=row_next(k,id);
#else
        auto moves=pair_next(k,id>>k,id&(lim-1));
#endif
        for(int next:moves){
            if(next<0 || next>=lim*lim || index[next]<0) throw std::logic_error("illegal destination");
            dest.push_back(index[next]);
        }
        off.push_back(dest.size());
    }
#ifdef ROW_VERSION
    int origin=index[lim-1];
#else
    int origin=index[0];
#endif
    std::vector<unsigned> now(states.size(),0), next(states.size(),0);
    now[origin]=1;
    std::ofstream out(argv[3]);
    if(!out) return 2;
    std::cerr<<"states "<<states.size()<<" edges "<<dest.size()<<std::endl;
    auto start=std::chrono::steady_clock::now();
    for(int n=0;n<terms;n++){
        out<<now[origin]<<'\n';
        if(n==terms-1) break;
        // The backward transfer uses contiguous predecessor rows and bounded integer sums.
        #pragma omp parallel for schedule(static)
        for(int s=0;s<(int)states.size();s++){
            unsigned sum=0;
            for(unsigned j=off[s];j<off[s+1];++j) sum+=now[dest[j]];
            next[s]=sum%65521u;
        }
        now.swap(next);
        if((n+1)%2048==0){
            out.flush();
            std::cerr<<n+1<<" terms "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<" seconds"<<std::endl;
        }
    }
    return out.good()?0:3;
}
