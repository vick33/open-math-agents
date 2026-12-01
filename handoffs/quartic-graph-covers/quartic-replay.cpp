#include <iostream>
#include <vector>
#include <fstream>
#include <string>
#include <array>
#include <cstdint>
using namespace std;
void rotate_values(uint64_t &one,uint64_t &two,uint64_t plus,uint64_t minus,uint64_t all){
    auto zero=all & ~(one|two);
    auto rest=~(plus|minus);
    auto newone=(one&rest)|(zero&plus)|(two&minus);
    auto newtwo=(two&rest)|(one&plus)|(zero&minus);
    one=newone;two=newtwo;
}
int main(int argc,char** argv){
    if(argc!=4)return 1;
    ifstream in(argv[1]);int dim,ct;in>>dim>>ct;
    if(!in||ct>=64||dim>=31)return 2;
    vector<uint64_t> pos(dim),neg(dim);
    uint64_t one=0,two=0,all=(uint64_t(1)<<ct)-1;
    for(int i=0;i<ct;++i){
        int sum=0;uint64_t bit=uint64_t(1)<<i;
        for(int j=0;j<dim;++j){
            int c;in>>c;sum+=c;
            if(c==1)pos[j]|=bit;
            if(c==2)neg[j]|=bit;
        }
        if(sum%3==1)one|=bit;if(sum%3==2)two|=bit;
    }
    uint64_t accepted=(one|two)==all;
    unsigned ways=1U<<(dim-1);unsigned prev=0;
    for(unsigned i=1;i<ways;++i){
        unsigned gray=i^(i>>1);int j=1+__builtin_ctz(gray^prev);
        if(gray>prev)
            rotate_values(one,two,pos[j],neg[j],all);
        else rotate_values(one,two,neg[j],pos[j],all);
        accepted+=((one|two)==all);prev=gray;
    }
    ifstream spec(argv[2]),cert(argv[3]);
    int n,m,d,r,q;spec>>n>>m>>d>>r>>q;
    if(!spec||!cert||d!=dim)return 3;
    vector<array<int,3>> edges(m);for(auto& row:edges)spec>>row[0]>>row[1]>>row[2];
    vector<vector<int>> matrix(q+d,vector<int>(d));
    for(auto& row:matrix)for(auto& x:row)spec>>x;
    uint64_t verified=0;unsigned mask=0,previous=0;string coloring;
    while(cert>>mask>>coloring){
        if((verified&&mask<=previous)||(mask&1)||mask>=(1U<<dim)||coloring.size()!=size_t(n))return 4;
        vector<int> t;
        for(auto& row:matrix){
            int sum=0;for(int j=0;j<d;++j)sum+=row[j]*(1+((mask>>j)&1));
            t.push_back(sum%3);
        }
        for(int i=0;i<q;++i)if(t[i]==0)return 5;
        for(auto [u,v,c]:edges){
            unsigned gain=c<0?0:t[q+c];
            if(coloring[u]<'0'||coloring[u]>'2'||coloring[v]<'0'||coloring[v]>'2')return 6;
            for(unsigned s=0;s<3;++s)
                if(((coloring[u]-'0'+s)%3)==((coloring[v]-'0'+s+gain)%3))return 7;
        }
        ++verified;previous=mask;
    }
    cout<<"independent full count "<<accepted<<" verified lifted-coloring certificates in shard "<<verified<<"\n";
}
