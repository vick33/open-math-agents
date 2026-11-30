#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
struct Row {array<int,4> v;uint64_t mask;};
struct Record {uint64_t key,mask;};
uint64_t pack(array<int,5> sums){uint64_t value=0;for(int x:sums){if(x<0||x>=512)return UINT64_MAX;value=value*512+unsigned(x);}return value;}
int main(int argc,char** argv){
    int S=stoi(argv[1]);if(S<8||S>240||S%2)return 2;
    vector<int> ps;vector<int> idx(S,-1);
    for(int p=2;p<S;p++){bool prime=true;for(int k=2;k*k<=p;k++)if(p%k==0){prime=false;break;}if(prime){idx[p]=int(ps.size());ps.push_back(p);}}
    vector<Row> rows;
    for(int a:ps)for(int b:ps)for(int c:ps){
        int d=S-a-b-c;if(d<2||d>=S||idx[d]<0)continue;
        array<int,4> x{a,b,c,d};uint64_t m=0;for(int v:x)m|=1ULL<<idx[v];
        if(__builtin_popcountll(m)==4)rows.push_back({x,m});
    }
    vector<Record> top;top.reserve(rows.size()*rows.size()/2);
    for(auto& R:rows)for(auto& Q:rows)if(!(R.mask&Q.mask)){
        auto& a=R.v;auto& b=Q.v;
        top.push_back({pack({a[0]+b[0],a[1]+b[1],a[2]+b[2],a[0]+b[1],a[3]+b[2]}),R.mask|Q.mask});
    }
    sort(top.begin(),top.end(),[](auto& a,auto& b){return a.key<b.key;});
    uint64_t solutions=0,matches=0;
    for(auto& R:rows)for(auto& Q:rows)if(!(R.mask&Q.mask)){
        auto& a=R.v;auto& b=Q.v;
        uint64_t k=pack({S-a[0]-b[0],S-a[1]-b[1],S-a[2]-b[2],S-a[2]-b[3],S-a[1]-b[0]});
        if(k==UINT64_MAX)continue;
        auto it=lower_bound(top.begin(),top.end(),k,[](const auto& rec,uint64_t key){return rec.key<key;});
        for(;it!=top.end()&&it->key==k;++it){matches++;if(!(it->mask&(R.mask|Q.mask)))solutions++;}
    }
    cout<<"{\"S\":"<<S<<",\"row_pairs\":"<<top.size()<<",\"matched_line_signatures\":"<<matches<<",\"ordered_solutions\":"<<solutions<<"}\n";
}
