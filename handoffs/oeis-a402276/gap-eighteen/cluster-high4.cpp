// Enumerate admissible patterns up to translation and reversal for a fixed gap.
// Omitting a residue class modulo an obstructing prime is necessary on every branch.
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <numeric>
#include <queue>
#include <random>
#include <vector>
#include <unordered_set>
using Vec=std::vector<int>;
int gap, best=0;
long long visits=0;
std::vector<int> primes, witness;
std::mt19937 rng(1700887);
Vec canon(Vec h){
 int xmin=h.front(), xmax=h.back();
 Vec refl; refl.reserve(h.size()); for(auto i=h.rbegin();i!=h.rend();i++)refl.push_back(xmax-*i);
 for(auto &x:h)x-=xmin;
 return std::min(h,refl);
}
std::vector<Vec> wheel(){
 int m=1;
 for(int p:primes){
  m*=p;
  Vec good;
  for(int x=0;x<m;x++)if(std::gcd(x,m)==1)good.push_back(x);
  Vec cuts;
  for(int i=0;i<int(good.size());++i) if(good[(i+1)%good.size()]+(i+1==int(good.size())?m:0)-good[i]>gap)cuts.push_back(i);
  if(cuts.empty())continue;
  std::vector<Vec> out;
  for(int i=0;i<int(cuts.size());i++){
   int a=cuts[i]+1,b=cuts[(i+1)%cuts.size()]+(i+1==int(cuts.size())?good.size():0);
   Vec v;
   for(int j=a;j<=b;j++)v.push_back(good[j%good.size()]+m*(j/int(good.size())));
   out.push_back(canon(v));
  }
  std::sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());
  std::sort(out.begin(),out.end(),[](auto &a,auto &b){return a.size()>b.size();});
  return out;
 }
 abort();
}
int firstprime(const Vec& h,int lo){
 for(int i=lo;i<int(primes.size())&&primes[i]<=int(h.size());i++){
  int p=primes[i];int ct=0;std::vector<bool> vis(p);
  for(int x:h){if(!vis[x%p])vis[x%p]=1,ct++;}
  if(ct==p)return i;
 }
 return -1;
}
std::vector<Vec> branch(const Vec& h,int p,int lb){
 std::vector<Vec> v;
 for(int r=0;r<p;r++){
  Vec part;
  for(int x:h){if(x%p==r)continue;
   if(!part.empty()&&x-part.back()>gap){if(int(part.size())>lb)v.push_back(std::move(part));part.clear();}
   part.push_back(x);
  }
  if(int(part.size())>lb)v.push_back(std::move(part));
 }
 std::sort(v.begin(),v.end(),[](auto &a,auto &b){return a.size()>b.size();});
 return v;
}
void record(const Vec&h){
 if(int(h.size())<=best)return;
 best=h.size();witness=canon(h);std::cout<<"NEW "<<best<<" span "<<witness.back()<<" at "<<visits<<"\n";
 for(int x:witness)std::cout<<x<<" ";std::cout<<"\n"<<std::flush;
}
void heuristic(Vec h,int run){
 int lo=0;
 for(;;){
  visits++;
  int id=firstprime(h,lo);if(id<0){record(h);return;}
  auto children=branch(h,primes[id],best); if(children.empty())return;
  int lim=1; int slack=(run%10==0?0:run%20);
  while(lim<int(children.size())&&lim<5&&children[lim].size()+slack>=children[0].size())lim++;
  h=std::move(children[rng()%lim]);lo=id+1;
 }
}

struct S{Vec h; int lo;};
void beam(std::vector<Vec> roots,int width){
 std::vector<S> frontier;
 for(auto &u:roots)frontier.push_back({std::move(u),0});
 for(int depth=0;!frontier.empty();depth++){
  std::vector<S> cand;
  for(auto &s:frontier){
   visits++; int id=firstprime(s.h,s.lo);
   if(id<0){record(s.h);continue;}
   for(auto &v:branch(s.h,primes[id],best))cand.push_back({canon(v),id+1});
  }
  std::sort(cand.begin(),cand.end(),[](auto&a,auto&b){if(a.h.size()!=b.h.size())return a.h.size()>b.h.size();return a.h<b.h;});
  cand.erase(std::unique(cand.begin(),cand.end(),[](auto&a,auto&b){return a.h==b.h;}),cand.end());
  if(int(cand.size())>width)cand.resize(width);
  std::cerr<<"beam "<<depth<<" retained "<<cand.size()<<" top "<<(cand.empty()?0:cand[0].h.size())<<" best "<<best<<"\n";
  frontier=std::move(cand);
 }
}
void dfs(const Vec& h,int lo){
 visits++; if(int(h.size())<=best) return;
 int id=firstprime(h,lo);if(id<0){record(h);return;}
 auto children=branch(h,primes[id],best);
 for(auto &c:children){
  if(int(c.size())<=best)break;
  dfs(c,id+1);
 }
}


struct RStats {int cap;int count;};
RStats cutoff(const Vec&h,int p,int lb){
 const int n=h.size();
 std::vector<int> last(p,-1),since(p),biggest(p),hits(p);
 for(int i=0;i<n;i++){
  int r=h[i]%p;hits[r]++;
  if(i && i+1<n && h[i+1]-h[i-1]>gap){
   biggest[r]=std::max(biggest[r],i-last[r]-1-since[r]);
   last[r]=i;since[r]=0;
  } else since[r]++;
 }
 int cap=0,count=0;
 for(int r=0;r<p;r++){
  if(!hits[r])return {n,-1};
  int v=std::max(biggest[r],n-last[r]-1-since[r]);
  cap=std::max(cap,v);count+=v>lb;
 }
 return {cap,count};
}
long long pruned=0;int width=10;
void betterdfs(const Vec&h,const Vec& candidates){
 visits++; if(visits%100000==0)std::cerr<<"visits "<<visits<<" pruned "<<pruned<<" best "<<best<<"\n";
 if(int(h.size())<=best)return;
 int choice=-1,cap=h.size()+1,ways=1e9,tried=0;
 Vec rest; rest.reserve(candidates.size());
 for(int p:candidates){
  if(p>int(h.size()))break;
  if(p<=gap){
   std::vector<bool> vis(p);for(int x:h)vis[x%p]=1;
   if(std::all_of(vis.begin(),vis.end(),[](bool b){return b;})){
    auto v=branch(h,p,best);Vec later;
    std::copy_if(candidates.begin(),candidates.end(),std::back_inserter(later),[&](int q){return q>p;});
    for(auto &c:v)betterdfs(c,later);
    return;
   }
   continue;
  }
  if(tried>=width && choice>=0){rest.push_back(p);continue;}
  auto ss=cutoff(h,p,best);
  if(ss.count<0)continue;
  if(ss.cap<=best){pruned++;return;}
  rest.push_back(p);tried++;
  if(ss.count<ways || (ss.count==ways && ss.cap<cap)){
   ways=ss.count;cap=ss.cap;choice=p;
  }
 }
 if(choice<0){record(h);return;}
 rest.erase(std::find(rest.begin(),rest.end(),choice));
 auto v=branch(h,choice,best);for(auto&c:v)if(int(c.size())>best)betterdfs(c,rest);
}

int main(int argc,char**argv){
 gap=argc>1?atoi(argv[1]):18;int trials=argc>2?atoi(argv[2]):1000;
 for(int p=2;p<50000;p++){bool ok=1;for(int q:primes){if(q*q>p)break;if(p%q==0){ok=0;break;}}if(ok)primes.push_back(p);}
 auto nodes=wheel();std::cerr<<"wheel "<<nodes.size()<<" max "<<nodes[0].size()<<" span "<<nodes[0].back()<<"\n";
 for(int t=0;t<trials;t++){auto ix=t==0 ? 0 : rng()%std::min(nodes.size(),size_t(5));heuristic(nodes[ix],t);}
 if(argc>3)beam(nodes,atoi(argv[3]));
 if(argc>4){int external=atoi(argv[4]);best=std::max(best,external);
  width=argc>5?atoi(argv[5]):10; for(auto &u:nodes)betterdfs(u,primes);
 }
 std::cerr<<"done best "<<best<<" visits "<<visits<<" pruned "<<pruned<<"\n";
}
