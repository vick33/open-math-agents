// Independent subset construction for the alternating binary word, with exact GMP counts.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <vector>

using Set=std::vector<uint32_t>;
struct Hash{
    size_t operator()(const Set& s) const {
        size_t h=1469598103934665603ull;
        for(uint32_t q:s) h=(h^q)*1099511628211ull;
        return h;
    }
};
Set target(const Set& state,int k,int bit){
    Set raw;
    for(uint32_t old:state){
        int len=31-__builtin_clz(old);
        if(len==k || (len&1)!=bit) continue;
        uint32_t queue=(old<<1)|bit;
        raw.push_back(queue);
        // Keep each intermediate queue, including the original appended one.
        for(int size=len+1;size>0;size--){
            uint32_t head=1u<<(size-1);
            if(((queue&head)!=0)!=(size%2!=0)) break;
            queue=head|(queue&(head-1));
            raw.push_back(queue);
        }
    }
    std::sort(raw.begin(),raw.end());
    raw.erase(std::unique(raw.begin(),raw.end()),raw.end());
    return raw;
}
struct Graph{std::vector<std::array<int,2>> next;std::vector<char> accepts;};
Graph build(int k){
    Graph G;
    std::unordered_map<Set,int,Hash> seen;
    std::vector<const Set*> states;
    seen.reserve(2u<<k);
    auto start=seen.emplace(Set{1},0);
    states.push_back(&start.first->first);
    for(size_t id=0;id<states.size();id++){
        std::array<int,2> edge{-1,-1};
        const Set& state=*states[id];
        G.accepts.push_back(state.front()==1);
        for(int b=0;b<=1;b++){
            Set dest=target(state,k,b);
            if(dest.empty())continue;
            auto [it,inserted]=seen.emplace(std::move(dest),states.size());
            if(inserted)states.push_back(&it->first);
            edge[b]=it->second;
        }
        G.next.push_back(edge);
    }
    return G;
}
int main(int argc,char** argv){
    if(argc!=4) return 2;
    int k=std::stoi(argv[1]),m=std::stoi(argv[2]),p=std::stoi(argv[3]);
    if(k<1 || k>24 || m<1 || p<=0)return 2;
    auto G=build(k);
    std::cerr<<G.next.size()<<" explicit queue subsets"<<std::endl;
    int n=G.next.size();
    std::vector<mpz_class> curr(n),other(n);
    for(int i=0;i<n;i++)curr[i]=G.accepts[i];
    for(int t=1;t<=m;t++){
        #pragma omp parallel for schedule(static)
        for(int i=0;i<n;i++){
            int a=G.next[i][0],b=G.next[i][1];
            if(a<0){if(b<0)other[i]=0;else other[i]=curr[b];}
            else if(b<0)other[i]=curr[a];
            else mpz_add(other[i].get_mpz_t(),curr[a].get_mpz_t(),curr[b].get_mpz_t());
        }
        curr.swap(other);
        if(t==738) std::cerr<<"checkpoint738 "<<curr[0]<<std::endl;
        if(t==40 || t==80 || t%100==0)
            std::cerr<<"n "<<t<<" output bits "<<mpz_sizeinbase(curr[0].get_mpz_t(),2)<<std::endl;
    }
    mpz_class a,b;
    mpz_ui_pow_ui(a.get_mpz_t(),p,m);
    mpz_ui_pow_ui(b.get_mpz_t(),1000,m);
    if(curr[0]*b<=a)throw std::runtime_error("requested rate was not exceeded");
    std::cout<<"width "<<k<<" length "<<m<<" states "<<n<<" exact_roots "<<curr[0]<<" lower_rate "<<p<<"/1000"<<std::endl;
}
