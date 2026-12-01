#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <string>
using namespace std;
struct Edge{int u,v,w;};
int main(int argc,char** argv){
 if(argc!=6&&argc!=7)return 1;
 ifstream in(argv[1]);int q=stoi(argv[2]),mode=stoi(argv[3]),shard=stoi(argv[4]);string source=argv[5];
 int n,b,m,d,t;in>>n>>b>>m>>d>>t;
 vector<int> cl(n);for(int& x:cl)in>>x;
 vector<Edge> e(m);vector<vector<pair<int,int>>> adj(n);
 for(auto& ed:e){in>>ed.u>>ed.v>>ed.w;adj[ed.u].push_back({ed.v,ed.w});adj[ed.v].push_back({ed.u,-ed.w});}
 vector<vector<vector<int>>> cycles(d+1);
 int ct=0;vector<int> walk,words;
 auto pent=[&](auto&& self,int start,int v)->void{
     if(walk.size()==5){
         if(walk[1]>walk[4])return;
         for(auto [u,w]:adj[v])if(u==start){
             auto cycle=words;if(w)cycle.push_back(w);
             int last=0;for(int a:cycle)last=max(last,abs(a));
             cycles[last].push_back(cycle);++ct;
         }
         return;
     }
     for(auto [u,w]:adj[v]){
         if(u<=start||find(walk.begin(),walk.end(),u)!=walk.end())continue;
         walk.push_back(u);if(w)words.push_back(w);self(self,start,u);if(w)words.pop_back();walk.pop_back();
     }
 };
 for(int u=0;u<n;++u){walk={u};pent(pent,u,u);}
 if((n==21&&ct!=49)||(n==25&&ct!=42)||!in)return 2;
 vector<vector<int>> p;vector<int> x(q);for(int i=0;i<q;++i)x[i]=i;
 map<vector<int>,int> lookup;
 do{lookup[x]=p.size();p.push_back(x);}while(next_permutation(x.begin(),x.end()));
 int N=p.size();vector<vector<int>> product(N,vector<int>(N));vector<int> inv(N);vector<char> fixed(N);
 for(int a=0;a<N;++a){
     for(int i=0;i<q;++i)if(p[a][i]==i)fixed[a]=1;
     for(int b=0;b<N;++b){
         for(int i=0;i<q;++i)x[i]=p[b][p[a][i]];
         int c=lookup.at(x);product[a][b]=c;if(c==0)inv[a]=b;
     }
 }
 vector<int> g(d);
 auto value=[&](int w){return w==0?0:(w>0?g[w-1]:inv[g[-w-1]]);};
 auto good=[&](int j){for(auto& word:cycles[j]){int c=0;for(int s:word)c=product[c][value(s)];if(fixed[c])return false;}return true;};
 auto reaches=[&](){
     vector<uint8_t> v(n*q);vector<int> queue{0};v[0]=1;
     for(size_t j=0;j<queue.size();++j){int idx=queue[j],base=idx/q,i=idx%q;for(auto [u,w]:adj[base]){
         int a=u*q+p[value(w)][i];if(!v[a]){v[a]=1;queue.push_back(a);}
     }}
     return queue.size()==v.size();
 };
 // Two tuples have the same key exactly when they differ by simultaneous relabeling.
 // For each possible root, name sheets by breadth-first discovery in generator order.
 // Encode the resulting tuple in base q!, then minimize over choices of root.
 ofstream keyfile;
 if(argc==7){keyfile.open(argv[6],ios::binary);if(!keyfile)return 8;}
 auto writekey=[&](){
     if(argc!=7)return;
     uint64_t best=UINT64_MAX;
     for(int root=0;root<q;++root){
         vector<int> label(q,-1), order{root};
         label[root]=0;
         for(size_t j=0;j<order.size();++j)for(int a:g){
             int v=p[a][order[j]];
             if(label[v]<0){label[v]=int(order.size());order.push_back(v);}
         }
         if(int(order.size())!=q)throw runtime_error("disconnected permutation tuple");
         uint64_t key=0;vector<int> perm(q);
         for(int a:g){
             for(int j=0;j<q;++j)perm[j]=label[p[a][order[j]]];
             key=key*N+lookup.at(perm);
         }
         best=min(best,key);
     }
     keyfile.write(reinterpret_cast<const char*>(&best),sizeof(best));
     if(!keyfile)throw runtime_error("key output failed");
 };
 if(mode==0){
     ifstream file(source);if(!file)return 3;
     uint64_t count=0;
     while(file>>g[0]){
         for(int j=1;j<d;++j)file>>g[j];
         string colors;file>>colors;bool quot=(int)colors.size()==b*q;
         if(!quot&&(int)colors.size()!=n*q)return 4;
         for(int j=1;j<=d;++j)if(!good(j))return 5;
         if(!reaches())return 6;
         for(auto ed:e)for(int i=0;i<q;++i){
             int u=quot?cl[ed.u]:ed.u,v=quot?cl[ed.v]:ed.v;
             char a=colors[u*q+i],c=colors[v*q+p[value(ed.w)][i]];
             if(a<'0'||a>'2'||c<'0'||c>'2'||a==c)return 7;
         }
         writekey();++count;
     }
     cout<<"independently checked "<<count<<" coloring and pentagon certificates\n";return 0;
 }
 uint64_t all=0,conn=0,prefix=0;
 auto dfs=[&](auto&& self,int i,const vector<int>& sym)->void{
     if(i==d){++all;if(reaches()){++conn;writekey();}return;}
     vector<uint8_t> seen(N);
     for(int a=N-1;a>=0;--a){
         if(seen[a])continue;
         vector<int> stab;
         for(int v:sym){
             seen[product[v][product[a][inv[v]]]]=1;
             if(product[a][v]==product[v][a])stab.push_back(v);
         }
         g[i]=a;if(!good(i+1))continue;
         if(i==1&&int(prefix++%2)!=shard)continue;
         self(self,i+1,stab);
     }
 };
 vector<int> sym(N);for(int i=0;i<N;++i)sym[i]=i;
 dfs(dfs,0,sym);
 cout<<"second traversal {"<<n<<","<<q<<","<<shard<<"} valid "<<all<<" connected "<<conn<<"\n";
}
