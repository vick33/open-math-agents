#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
struct Form{
    unsigned once=0,twice=0;
    int baseline=0;
    int value(unsigned bits)const{
        return (baseline+__builtin_popcount(once&bits)+2*__builtin_popcount(twice&bits))%3;
    }
};
struct Edge{int u,v,ch;};
struct Neighbor{int v,gain;};
bool color_search(const vector<vector<Neighbor>>& g,vector<int>& col,int left){
    if(!left)return true;
    int chosen=-1,legal=0,min_count=4;
    for(int u=0;u<(int)col.size();++u)if(col[u]<0){
        int allowed=7;
        for(auto nb:g[u])if(col[nb.v]>=0)
            allowed &= ~(1<<((col[nb.v]+nb.gain)%3));
        int count=__builtin_popcount((unsigned)allowed);
        if(!count)return false;
        if(count<min_count){chosen=u;legal=allowed;min_count=count;}
    }
    for(int c=0;c<3;++c)if(legal>>c&1){
        col[chosen]=c;
        if(color_search(g,col,left-1))return true;
        col[chosen]=-1;
    }
    return false;
}
int main(int argc,char** argv){
    if(argc!=5)return 1;
    ifstream in(argv[1]);ofstream out(argv[2]);
    int shard=stoi(argv[3]),shards=stoi(argv[4]);
    int n,m,d,r,q;in>>n>>m>>d>>r>>q;
    if(!in||!out||d>=31||r!=d||shard<0||shard>=shards)return 2;
    vector<Edge> edges(m);for(auto& e:edges)in>>e.u>>e.v>>e.ch;
    vector<Form> forms(q+d);
    for(auto& f:forms)for(int j=0;j<d;++j){
        int c;in>>c;if(c==1)f.once|=1u<<j;if(c==2)f.twice|=1u<<j;
        f.baseline+=c;
    }
    if(!in)return 3;
    unsigned ways=1u<<(d-1);
    uint64_t valid=0,equivariant=0,other=0,failed=0;
    for(unsigned idx=shard;idx<ways;idx+=shards){
        unsigned mask=idx<<1;
        bool good=true;
        for(int i=0;i<q;++i)if(!forms[i].value(mask)){good=false;break;}
        if(!good)continue;
        ++valid;
        vector<vector<Neighbor>> adj(n);
        vector<int> volts;
        for(auto e:edges){
            int a=e.ch<0?0:forms[q+e.ch].value(mask);
            volts.push_back(a);adj[e.u].push_back({e.v,a});adj[e.v].push_back({e.u,(3-a)%3});
        }
        vector<int> c(n,-1);c[0]=0;
        bool ok=color_search(adj,c,n-1);
        if(ok)++equivariant;
        else{
            vector<vector<Neighbor>> lift(3*n);
            for(int i=0;i<m;++i){
                auto e=edges[i];int a=volts[i];
                for(int b=0;b<3;++b){
                    int u=e.u*3+b,v=e.v*3+(b+a)%3;
                    lift[u].push_back({v,0});lift[v].push_back({u,0});
                }
            }
            c.assign(3*n,-1);c[0]=0;
            if(color_search(lift,c,3*n-1))++other;else{++failed;c.clear();}
        }
        out<<mask<<' ';for(auto v:c)out<<v;out<<'\n';
    }
    cout<<"{\"n\":"<<n<<",\"shard\":"<<shard<<",\"shards\":"<<shards<<",\"valid\":"<<valid<<",\"equivariant\":"<<equivariant<<",\"other\":"<<other<<",\"failed\":"<<failed<<"}\n";
}
