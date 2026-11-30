#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
#include "gaston-optimist-doubles.cpp"
#include "gaston-optimist-linear-pivots-retry.cpp"
using std::vector;
vector<int> insert(const vector<int>& q,int a){
    int n=q.size();vector<int> p(n+1);p[0]=a;
    for(int j=0;j<n;++j)p[j<a?j+n+1-a:j+1-a]=q[j]+(q[j]>=a);
    return p;
}
bool verify(){
    uint64_t tests=0;
    for(int n=1;n<=8;++n){
        vector<int> p(n);iota(p.begin(),p.end(),0);
        do{
            auto counts=doubling_after(p);
            for(int a=1;a<=n;++a){
                const auto q=insert(p,a);
                int hits=0;for(int j=0;j<=n;++j)hits+=j==(2*q[j])%(n+1);
                if(counts[a]!=hits)return false;
                ++tests;
            }
        }while(std::next_permutation(p.begin(),p.end()));
    }
    std::cerr<<"Validated "<<tests<<" next-pivot doubling counts\n";return true;
}
int main(int argc,char** argv){
    if(argc!=4)return 1;
    const int first=std::stoi(argv[1]),last=std::stoi(argv[2]),target=std::stoi(argv[3]);
    if(target>8192||first<0||last<=first||last>128)return 2;
    if(!verify())return 3;
    for(int seed=first;seed<last;++seed){
        std::mt19937_64 gen(30112026+seed);
        vector<int> q={5,7,4,2,0,9,3,6,1,8};double logmass=0;
        for(int n=q.size();n<=target;++n){
            auto choices=legal(q);auto counts=doubling_after(q);
            const int cutoff=std::max(4,int(std::ceil(std::sqrt(n))));
            vector<int> good;for(int a:choices)if(counts[a]<=cutoff)good.push_back(a);
            if(good.empty()||n==target||(n&(n-1))==0){
                std::cout<<"{\"seed\":"<<seed<<",\"n\":"<<n<<",\"legal\":"<<choices.size()<<",\"kept\":"<<good.size()<<",\"log_paths_weight\":"<<logmass<<"}\n";
            }
            if(good.empty()||n==target)break;
            logmass+=std::log(double(good.size()));
            q=insert(q,good[std::uniform_int_distribution<int>(0,good.size()-1)(gen)]);
        }
    }
}
