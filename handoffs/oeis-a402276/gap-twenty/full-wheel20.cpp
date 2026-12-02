// Enumerate the reduced residues over one complete primorial period directly.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
int main(int argc,char**argv){
    if(argc!=2)return 2;
    constexpr int P=223092870,G=20,T=1016;
    constexpr int small=30030;
    std::array<unsigned char,small> good{};
    for(int i=0;i<small;++i)good[i]=std::gcd(i,small)==1;
    auto survives=[&](int i){return good[i%small]&&i%17&&i%19&&i%23;};
    int cut=0,previous=0;
    for(int i=1;i<P;i+=2)if(survives(i)){
        if(previous&&i-previous>G){cut=i;break;}previous=i;
    }
    if(!cut)return 3;
    std::vector<int> part;
    std::set<std::vector<int>> distinct;
    unsigned long long all=0,large=0,parts=0;
    auto flush=[&](){
        if(part.empty())return;
        ++parts;
        if(part.size()>=T){
            ++large;int first=part.front(),last=part.back();
            std::vector<int> x,y;
            for(int t:part)x.push_back(t-first);
            for(auto j=part.rbegin();j!=part.rend();++j)y.push_back(last-*j);
            distinct.insert(std::min(x,y));
        }
        part.clear();
    };
    for(int i=cut;i<cut+P;i+=2)if(survives(i)){
        if(!part.empty()&&i-part.back()>G)flush();
        part.push_back(i);++all;
    }
    flush();
    if(all!=1ULL*1*2*4*6*10*12*16*18*22)return 4;
    std::vector<std::vector<int>> rows(distinct.begin(),distinct.end());
    std::sort(rows.begin(),rows.end(),[](auto const&a,auto const&b){return a.size()!=b.size()?a.size()>b.size():a<b;});
    std::ofstream out(argv[1]);for(auto& x:rows){for(size_t i=0;i<x.size();++i){if(i)out<<" ";out<<x[i];}out<<"\n";}
    std::cout<<"period "<<P<<" survivors "<<all<<" components "<<parts<<" large "<<large<<" normalized "<<rows.size()<<" maximum "<<rows.front().size()<<"\n";
}

