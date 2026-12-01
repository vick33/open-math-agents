#include <cstdint>
#include <vector>
#include <algorithm>
#include <fstream>
#include <iostream>
#include <array>
#include <queue>
#include "gaston-quartic-dsatur.cpp"
using namespace std;
int main(int argc,char** argv){
    if(argc!=4)return 1;
    ifstream in(argv[1]);ofstream out(argv[2]);int shard=stoi(argv[3]),n,m;in>>n>>m;
    vector<array<int,4>> e(m);for(auto& x:e)for(auto& y:x)in>>y;
    if(!in||n!=5||m!=10||shard<0||shard>1)return 2;
    uint64_t rep=0,large=0,colored=0;
    for(int id=shard;id<15625;id+=2){
        int code=id;vector<int> volts;
        for(auto [u,v,r,ch]:e){int x=r;if(ch){x+=5*(code%5);code/=5;}volts.push_back(x);}
        if(code)return 3;
        bool canonical=true;
        for(int t:{6,11,16,21}){
            vector<int> alt;for(int x:volts)alt.push_back(x*t%25);
            if(alt<volts)canonical=false;
        }
        if(!canonical)continue;
        ++rep;
        vector<pair<int,int>> pairs;vector<vector<int>> adj(125);
        for(int j=0;j<m;++j)for(int b=0;b<25;++b){
            int u=25*e[j][0]+b,v=25*e[j][1]+(b+volts[j])%25;
            pairs.emplace_back(u,v);adj[u].push_back(v);adj[v].push_back(u);
        }
        bool good=true;
        for(int r=0;r<n&&good;++r){
            vector<int> d(125,-1),par(125,-1),queue{25*r};d[25*r]=0;
            for(size_t j=0;j<queue.size()&&good;++j){
                int u=queue[j];if(d[u]>2)continue;
                for(int v:adj[u]){
                    if(d[v]<0){d[v]=d[u]+1;par[v]=u;queue.push_back(v);}
                    else if(par[u]!=v&&par[v]!=u&&d[v]+d[u]+1<=5){good=false;break;}
                }
            }
        }
        if(!good)continue;
        ++large;
        auto colors=find_three(125,pairs);
        if(!colors.empty()){
            for(auto [u,v]:pairs)if(colors[u]==colors[v])return 4;
            ++colored;
        }
        out<<id<<' ';for(auto c:colors)out<<c;out<<'\n';
    }
    cout<<"canonical tuples "<<rep<<" girth>=6 "<<large<<" colored "<<colored<<"\n";
}
