#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
#include "gaston-quartic-dsatur.cpp"
using namespace std;
struct Edge { int u,v,g; };
bool test_solver(){
    for(int n=1;n<=5;++n){
        vector<pair<int,int>> pairs;for(int u=0;u<n;++u)for(int v=u+1;v<n;++v)pairs.emplace_back(u,v);
        for(unsigned bits=0;bits<(1u<<pairs.size());++bits){
            vector<pair<int,int>> e;for(unsigned i=0;i<pairs.size();++i) if(bits>>i&1)e.push_back(pairs[i]);
            int bound=1;for(int i=0;i<n;++i)bound*=3;bool yes=false;
            for(int code=0;code<bound&&!yes;++code){
                int s=code;int c[5];for(int i=0;i<n;++i){c[i]=s%3;s/=3;}
                yes=all_of(e.begin(),e.end(),[&](auto v){return c[v.first]!=c[v.second];});
            }
            auto sol=find_three(n,e);
            if(yes!=(sol.size()==size_t(n)))return false;
            if(yes)for(auto [u,v]:e)if(sol[u]==sol[v])return false;
        }
    }
    return find_three(1,{{0,0}}).empty();
}
int main(int argc,char** argv){
    if(argc!=6||!test_solver())return 1;
    ifstream in(argv[1]);ofstream cert(argv[2]);int sheets=stoi(argv[3]),shard=stoi(argv[4]),shards=stoi(argv[5]);
    int n,base,m,dim,q;in>>n>>base>>m>>dim>>q;
    if(!in||!cert||sheets<2||sheets>6||shard<0||shard>=shards||n*sheets>160)return 2;
    vector<int> vert(n);for(int& v:vert)in>>v;
    vector<Edge> edges(m);for(auto& e:edges)in>>e.u>>e.v>>e.g;
    vector<vector<vector<int>>> words(dim+1);
    for(int i=0;i<q;++i){
        int len;in>>len;vector<int> w(len);int last=0;
        for(int& v:w){in>>v;last=max(last,abs(v));}
        words[last].push_back(w);
    }
    vector<vector<int>> p;vector<int> v(sheets);iota(v.begin(),v.end(),0);
    map<vector<int>,int> lookup;
    do{lookup[v]=p.size();p.push_back(v);}while(next_permutation(v.begin(),v.end()));
    int order=p.size();vector<vector<int>> mul(order,vector<int>(order));
    vector<int> inv(order);vector<bool> der(order);
    for(int a=0;a<order;++a){
        der[a]=true;for(int i=0;i<sheets;++i)if(p[a][i]==i)der[a]=false;
        for(int b=0;b<order;++b){
            for(int i=0;i<sheets;++i)v[i]=p[b][p[a][i]];
            mul[a][b]=lookup.at(v);if(mul[a][b]==0)inv[a]=b;
        }
    }
    vector<vector<int>> conjugate(order,vector<int>(order));
    for(int a=0;a<order;++a)for(int t=0;t<order;++t) conjugate[a][t]=mul[mul[inv[t]][a]][t];
    vector<int> gens(dim);uint64_t prefix=0,all=0,connected=0,small=0,big=0,fail=0;
    auto perm_of=[&](int w){return w==0?0:(w>0?gens[w-1]:inv[gens[-w-1]]);};
    auto dfs=[&](auto&& self,int depth,const vector<int>& stabilizer)->void{
        if(depth==dim){
            ++all;vector<int> orbit{0};vector<bool> seen(sheets,false);seen[0]=true;
            for(size_t j=0;j<orbit.size();++j)for(int t:gens){
                int a=p[t][orbit[j]];if(!seen[a]){seen[a]=true;orbit.push_back(a);}
            }
            if(orbit.size()!=size_t(sheets))return;
            
            if(sheets==5 && n==25){
                vector<vector<int>> ad(n*sheets);
                for(auto e:edges){
                    int t=perm_of(e.g);
                    for(int i=0;i<sheets;++i){int u=e.u*sheets+i,v=e.v*sheets+p[t][i];ad[u].push_back(v);ad[v].push_back(u);}
                }
                vector<int> reach{0};vector<char> mark(n*sheets);mark[0]=1;
                for(size_t j=0;j<reach.size();++j)for(int w:ad[reach[j]])if(!mark[w]){mark[w]=1;reach.push_back(w);}
                if(reach.size()!=mark.size())return;
            }

            ++connected;
            auto lifted=[&](bool quotient){
                vector<pair<int,int>> ed;
                for(auto e:edges){
                    int a=quotient?vert[e.u]:e.u,b=quotient?vert[e.v]:e.v,t=perm_of(e.g);
                    for(int i=0;i<sheets;++i)ed.emplace_back(a*sheets+i,b*sheets+p[t][i]);
                }
                return ed;
            };
            auto ce=lifted(true);auto c=find_three(base*sheets,ce);
            if(c.empty()){
                ce=lifted(false);c=find_three(n*sheets,ce);
                if(c.empty())++fail;else ++big;
            }else ++small;
            if(!c.empty())for(auto [a,b]:ce)if(c[a]==c[b])throw runtime_error("invalid coloring");
            for(int t:gens)cert<<t<<' ';for(int x:c)cert<<x;cert<<'\n';
            return;
        }
        for(int t=0;t<order;++t){
            vector<int> stab;
            bool first=true;
            for(int s:stabilizer){
                int other=conjugate[t][s];
                if(other<t){first=false;break;}if(other==t)stab.push_back(s);
            }
            if(!first)continue;
            gens[depth]=t;
            bool ok=true;
            for(auto& word:words[depth+1]){
                int a=0;for(int w:word)a=mul[a][perm_of(w)];
                if(!der[a]){ok=false;break;}
            }
            if(ok&&(depth!=1||prefix++%shards==uint64_t(shard)))self(self,depth+1,stab);
        }
    };
    vector<int> stab(order);iota(stab.begin(),stab.end(),0);dfs(dfs,0,stab);
    cout<<"{\"n\":"<<n<<",\"sheets\":"<<sheets<<",\"shard\":"<<shard<<",\"shards\":"<<shards<<",\"all\":"<<all<<",\"transitive\":"<<connected<<",\"quotient_color\":"<<small<<",\"full_color\":"<<big<<",\"uncolorable\":"<<fail<<"}\n";
}
