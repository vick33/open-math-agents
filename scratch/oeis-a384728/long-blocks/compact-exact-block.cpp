#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <tuple>
#include <vector>
#include "gaston-shuffle-step.cpp"
#include "beauty-shuffle-certificate.cpp"
using Edges=std::vector<std::array<int,2>>;

void check_certificate_helper(){
    Edges edges{{0,0},{-1,0}};
    if(!certificate_ok(edges,{1,0},2,1) || certificate_ok(edges,{0,0},1,1) ||
       certificate_ok(edges,{1,2},1,1) || certificate_ok({{1,1}},{1},1,1) ||
       certificate_ok({{-2,0}},{1},1,1) || !certificate_ok({{0,0}},{UINT64_MAX},2,1))
        throw std::logic_error("subeigenvector helper");
}
struct Graph{std::vector<uint64_t> masks;Edges edges;};
Graph build(int K){
    Graph G;
    std::unordered_map<uint64_t,int> ids;
    ids.reserve(2u<<K);ids.emplace(1,0);G.masks.push_back(1);
    for(size_t i=0;i<G.masks.size();i++){
        std::array<int,2> edge{-1,-1};
        for(int b=0;b<=1;b++){
            const uint64_t dest=advance_state(K,G.masks[i],b);
            if(dest==UINT64_MAX) continue;
            auto [it,inserted]=ids.emplace(dest,G.masks.size());
            if(inserted) G.masks.push_back(dest);
            edge[b]=it->second;
        }
        G.edges.push_back(edge);
    }
    return G;
}
void oracle(){
    for(const auto &[K,nodes,target]:std::vector<std::tuple<int,int,long long>>{{4,16,17705},{8,270,2684565},{10,1106,4967786},{12,4507,6583259}}){
        auto G=build(K);
        if(G.edges.size()!=size_t(nodes)) throw std::logic_error("state count");
        std::vector<uint64_t> dp(nodes);
        for(int i=0;i<nodes;i++) dp[i]=G.masks[i]&1;
        for(int t=0;t<40;t++){
            auto old=dp;
            for(int i=0;i<nodes;i++){
                dp[i]=0;for(int j:G.edges[i]) if(j>=0)dp[i]+=old[j];
            }
        }
        if(dp[0]!=static_cast<uint64_t>(target))throw std::logic_error("accepted root count");
    }
}


#include <gmpxx.h>
int main(int argc,char** argv){
    if(argc!=3)return 1;
    int k=std::stoi(argv[1]),m=std::stoi(argv[2]);
    check_certificate_helper();oracle();
    Graph g=build(k); const int ns=int(g.edges.size());
    std::vector<mpz_class> old(ns),now(ns);
    for(int i=0;i<ns;++i) old[i]=g.masks[i]&1;
    for(int step=1;step<=m;++step){
        #pragma omp parallel for schedule(static)
        for(int i=0;i<ns;++i){
            const auto [a,b]=g.edges[i];
            if(a<0) mpz_set_ui(now[i].get_mpz_t(),0);
            else mpz_set(now[i].get_mpz_t(),old[a].get_mpz_t());
            if(b>=0) mpz_add(now[i].get_mpz_t(),now[i].get_mpz_t(),old[b].get_mpz_t());
        }
        old.swap(now);
        if(step==738 || step==1476 || step==m)
            std::cout<<"width "<<k<<" length "<<step<<" states "<<ns<<" exact_roots "<<old[0]<<std::endl;
        if(step%500==0)std::cerr<<"step "<<step<<std::endl;
    }
}
