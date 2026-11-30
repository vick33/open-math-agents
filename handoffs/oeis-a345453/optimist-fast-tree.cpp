#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include "gaston-optimist-linear-pivots-retry.cpp"
using std::vector;
extern "C" int list_pivots(const int* p,int n,int* out){auto v=legal(vector<int>(p,p+n));std::copy(v.begin(),v.end(),out);return v.size();}
extern "C" uint64_t extension_mask(const int* p,int n){uint64_t z=0;for(int a:legal(vector<int>(p,p+n)))z|=uint64_t(1)<<a;return z;}
std::array<uint64_t,24> counts{};
void tree(const vector<int>& q,int depth){
    const int m=q.size();
    ++counts[m];
    if(m==depth)return;
    const auto choices=legal(q);
    if(m+1==depth){counts[m+1]+=choices.size();return;}
    vector<int> p(m+1);
    for(int a:choices){
        p[0]=a;
        for(int i=0;i<m;++i){
            int pos=i<a?i+(m+1-a):i+1-a,v=q[i];
            p[pos]=v+(v>=a);
        }
        tree(p,depth);
    }
}
int main(int argc,char** argv){
    if(argc!=3)return 1;
    int seed=std::stoi(argv[1]),depth=std::stoi(argv[2]);
    const vector<vector<int>> roots={{1,0,3,2},{1,3,0,2},{2,0,3,1},{2,3,1,0},{3,2,0,1},{3,2,1,0}};
    if(seed<0||seed>5||depth<4||depth>22)return 2;
    tree(roots[seed],depth);
    std::cout<<"{\"seed\":"<<seed<<",\"sizes\":[";
    for(int i=4;i<=depth;++i)std::cout<<(i>4?",":"")<<counts[i];
    std::cout<<"]}\n";
}
