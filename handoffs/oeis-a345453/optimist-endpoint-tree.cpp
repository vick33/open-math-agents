#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include "gaston-optimist-extensions-retry.cpp"
using std::vector;
std::array<uint64_t,24> level{};
void visit(const vector<int>& p,int cutoff) {
    ++level[p.size()];
    if(static_cast<int>(p.size())==cutoff) return;
    for(const auto& child:extensions(p)) visit(child,cutoff);
}
extern "C" uint64_t extension_mask(const int* a,int n) {
    uint64_t mask=0;
    for(const auto& p:extensions(vector<int>(a,a+n)))mask|=(uint64_t(1)<<p[0]);
    return mask;
}
int main(int argc,char** argv){
    if(argc!=3)return 1;
    int seed=std::stoi(argv[1]),n=std::stoi(argv[2]);
    const vector<vector<int>> roots={{1,0,3,2},{1,3,0,2},{2,0,3,1},{2,3,1,0},{3,2,0,1},{3,2,1,0}};
    if(seed<0||seed>=6||n<4||n>22)return 2;
    visit(roots.at(seed),n);
    std::cout<<"{\"seed\":"<<seed<<",\"sizes\":[";
    for(int i=4;i<=n;++i)std::cout<<(i>4?",":"")<<level[i];
    std::cout<<"]}\n";
}
