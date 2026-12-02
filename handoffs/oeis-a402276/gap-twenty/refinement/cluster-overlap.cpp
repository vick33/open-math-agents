// Enumerate admissible patterns up to translation and reversal for a fixed gap.
// Omitting a residue class modulo an obstructing prime is necessary on every branch.
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <sstream>
#include <fstream>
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
// Sites in each external root are nonnegative and descendants retain them.
std::vector<std::vector<unsigned short>> residueTable;
void initTable(const Vec& h) {
 int largest=0; for(int x:h)largest=std::max(largest,x);
 if(residueTable.size()<=size_t(h.size()))residueTable.resize(h.size()+1);
 for(int p:primes){
  if(p>int(h.size()))break;
  auto &v=residueTable[p];const int base=v.size();
  if(base>largest)continue;
  v.resize(largest+1);for(int x=base;x<=largest;x++)v[x]=x%p;
 }
}
inline int res(int x,int p){return residueTable[p][x];}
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
  int r=res(h[i],p);hits[r]++;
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

struct Options {
 int p, ways=0, cap=0, mincost;
 Vec left,right,cost;
 Options(const Vec& h,int p_,int target) : p(p_),mincost(h.size()),
   left(p),right(p),cost(p) {
  const int n=h.size();
  Vec last(p,-1),since(p),hits(p);
  auto part=[&](int r,int lastidx){
    int kept=lastidx-last[r]-since[r];
    cap=std::max(cap,kept);
    if(kept>=target){
      if(cost[r])std::abort(); // only used when |H|<2*target
      ways++;left[r]=last[r]+1;right[r]=lastidx;
      cost[r]=n-kept;mincost=std::min(mincost,cost[r]);
    }
  };
  for(int i=0;i<n;i++){
   int r=res(h[i],p);hits[r]++;
   if(i && i+1<n && h[i+1]-h[i-1]>gap){
     part(r,i-1);last[r]=i;since[r]=0;
   } else since[r]++;
  }
  if(std::find(hits.begin(),hits.end(),0)!=hits.end()){ways=-1;return;}
  for(int r=0;r<p;r++)part(r,n-1);
 }
 bool force(const Vec& h,Vec& survivors) const {
  const int n=h.size();
  int lo=n,lo2=n,rlo=-1,hi=-1,hi2=-1,rhi=-1;
  for(int r=0;r<p;r++)if(cost[r]){
   int l=left[r],u=right[r];
   if(l<lo){lo2=lo;lo=l;rlo=r;}else if(l<lo2)lo2=l;
   if(u>hi){hi2=hi;hi=u;rhi=r;}else if(u>hi2)hi2=u;
  }
  // With n<2*target, all intervals of length >=target meet.
  // Between the second starts/ends at least two residues can keep every site.
  auto absent=[&](int i){
   return i<lo || i>hi || (i<lo2 && res(h[i],p)==rlo) || (i>hi2 && res(h[i],p)==rhi);
  };
  if(lo==0 && hi==n-1){
   bool found=false;
   for(int i=0;i<lo2 && !found;i++)found=absent(i);
   for(int i=std::max(hi2+1,lo2);i<n && !found;i++)found=absent(i);
   if(!found)return false;
  }
  survivors.reserve(n);
  for(int i=lo;i<=hi;i++)if(!absent(i))survivors.push_back(h[i]);
  return int(survivors.size())<n;
 }
 void addCharges(const Vec& h,Vec& total,int scale) const{
  int n=h.size();Vec w(p,0),leftmax(n),rightmax(n);
  for(int r=0;r<p;r++)if(cost[r]){
   w[r]=(mincost*scale+cost[r]-1)/cost[r];
   if(left[r])leftmax[left[r]-1]=std::max(leftmax[left[r]-1],w[r]);
   if(right[r]+1<n)rightmax[right[r]+1]=std::max(rightmax[right[r]+1],w[r]);
  }
  for(int i=n-2;i>=0;i--)leftmax[i]=std::max(leftmax[i],leftmax[i+1]);
  for(int i=1;i<n;i++)rightmax[i]=std::max(rightmax[i],rightmax[i-1]);
  for(int i=0;i<n;i++)total[i]+=std::max({leftmax[i],rightmax[i],w[res(h[i],p)]});
 }
};
bool fullCharge(const Vec&h,std::vector<Options>& opts,int target){
 const int n=h.size(),budget=n-target,S=8192;
 if(budget>95 || budget<1 || opts.size()<2)return false;
 std::vector<std::pair<int,int>> keys;
 for(int k=0;k<int(opts.size());k++)keys.push_back({1000*opts[k].ways/opts[k].p,k});
 std::sort(keys.begin(),keys.end());
 Vec total(n),work;int demand=0,done=0;
 for(auto [unused,id]:keys){
   opts[id].addCharges(h,total,S);
   demand+=S*opts[id].mincost;done++;
   if(done<2)continue;
   work=total;std::nth_element(work.begin(),work.begin()+budget,work.end(),std::greater<int>());
   if(std::accumulate(work.begin(),work.begin()+budget,0ll)<demand)return true;
 }
 return false;
}

// Dual packing: integer point budgets are shared between the obstructing primes.
// All declared lower bounds remain valid after any redistribution of weights.
Vec seedSite;int requiredOverlap=0;
long long overlapCuts=0,overlapOptions=0;
int overlap(const Vec& h){int z=0;for(int x:h)if(x<int(seedSite.size()))z+=seedSite[x];return z;}
int site(int x){return x<int(seedSite.size())?seedSite[x]:0;}
void protectSeed(const Vec&h,Options&op,const Vec&prefix){
 const int n=h.size();Vec lost(op.p);
 for(int i=0;i<n;i++)if(site(h[i])){
  int r=res(h[i],op.p);if(op.cost[r] && op.left[r]<=i && i<=op.right[r])lost[r]++;
 }
 for(int r=0;r<op.p;r++)if(op.cost[r] &&
   prefix[op.right[r]+1]-prefix[op.left[r]]-lost[r]<requiredOverlap){
  op.cost[r]=0;op.ways--;overlapOptions++;
 }
 op.mincost=n;op.cap=0;for(int c:op.cost)if(c){
  op.mincost=std::min(op.mincost,c);op.cap=std::max(op.cap,n-c);}
}
long long eliminations=0, reduced=0;
bool packCharge(const Vec& h,std::vector<Options>& opts,int target,bool red=false){
 const int n=h.size(),budget=red ? overlap(h)-requiredOverlap : n-target,S=1024;
 if(budget<1 || budget>140 || opts.size()<2)return false;
 const int m=opts.size();
 Vec order(m);std::iota(order.begin(),order.end(),0);
 std::sort(order.begin(),order.end(),[&](int a,int b){
   long long lhs=1LL*opts[a].ways*opts[b].p, rhs=1LL*opts[b].ways*opts[a].p;
   return lhs!=rhs ? lhs<rhs : a<b;
 });
 Vec spare(n,S),prefix(n+1),leftmax(n),rightmax(n),saved(m); if(red)for(int i=0;i<n;i++)spare[i]=S*site(h[i]);
 std::vector<Vec> assigned(m);
 int demand=0,last=0;
 for(int sweep=0;sweep<3;sweep++){
  if(sweep)std::reverse(order.begin(),order.end());
  for(int id:order){
   auto&op=opts[id];auto&weight=assigned[id];
   if(weight.empty())weight.assign(n,0);
   for(int i=0;i<n;i++){spare[i]+=weight[i];prefix[i+1]=prefix[i]+spare[i];}
   Vec denom(op.p),ratio(op.p);
   int pos=0;
   for(int r=0;r<op.p;r++)if(op.cost[r]){
     denom[r]=prefix[op.left[r]]+prefix[n]-prefix[op.right[r]+1];
     pos++;
   }
   for(int i=0;i<n;i++){int r=res(h[i],op.p);
     if(op.cost[r]&&op.left[r]<=i&&i<=op.right[r])denom[r]+=spare[i];}
   // Protect all other groups' guaranteed demands. The full remaining
   // capacity available for id is spare + its own previous allocation.
   // Deleting this entire compulsory option would exceed the total budget.
   const int allowance=S*budget-(demand-saved[id]);
   bool ruled=false;
   for(int r=0;r<op.p;r++)if(op.cost[r] && denom[r]>allowance){
    op.cost[r]=0;op.ways--;eliminations++;ruled=true;
   }
   if(!op.ways)return true;
   if(ruled){op.mincost=n;op.cap=0;for(int cost:op.cost)if(cost){
    op.mincost=std::min(op.mincost,cost);op.cap=std::max(op.cap,n-cost);
   }}
   int lower=1000000000;
   for(int r=0;r<op.p;r++)if(op.cost[r])lower=std::min(lower,denom[r]);
   if(lower<saved[id])std::abort();
   demand+=lower-saved[id];saved[id]=lower;
   if(demand>S*budget)return true;
   std::fill(leftmax.begin(),leftmax.end(),0);std::fill(rightmax.begin(),rightmax.end(),0);
   // ratio uses a fixed power-of-two grid; round upward at both divisions.
   constexpr int grid=1024;
   if(lower>0)for(int r=0;r<op.p;r++)if(op.cost[r]){
     ratio[r]=int((1LL*lower*grid+denom[r]-1)/denom[r]);
     if(op.left[r])leftmax[op.left[r]-1]=std::max(leftmax[op.left[r]-1],ratio[r]);
     if(op.right[r]+1<n)rightmax[op.right[r]+1]=std::max(rightmax[op.right[r]+1],ratio[r]);
   }
   for(int i=n-2;i>=0;i--)leftmax[i]=std::max(leftmax[i],leftmax[i+1]);
   for(int i=1;i<n;i++)rightmax[i]=std::max(rightmax[i],rightmax[i-1]);
   for(int i=0;i<n;i++){int factor=std::max({leftmax[i],rightmax[i],ratio[res(h[i],op.p)]});
     weight[i]=(factor*spare[i]+grid-1)/grid;spare[i]-=weight[i];}
  }
  if(demand==last)break;last=demand;
 }
 return false;
}

long long packed=0;
long long pruned=0,dual=0,forced=0;int width=10;
void betterdfs(const Vec&h,const Vec& candidates);
void components(const Vec&joined,const Vec&pr){
 Vec part;
 for(int x:joined){
   if(!part.empty() && x-part.back()>gap){
     if(int(part.size())>best) betterdfs(part,pr);
     part.clear();
   }
   part.push_back(x);
 }
 if(int(part.size())>best)betterdfs(part,pr);
}
void betterdfs(const Vec&h,const Vec& candidates){
 visits++; if(visits%100000==0)std::cerr<<"visits "<<visits<<" pruned "<<pruned<<" dual "<<dual<<" packed "<<packed<<" forced "<<forced<<" best "<<best<<"\n";
 const int n=h.size(),target=best+1;
 if(n<target)return;
 Vec pre(n+1);for(int i=0;i<n;i++)pre[i+1]=pre[i]+site(h[i]);
 if(pre[n]<requiredOverlap){overlapCuts++;return;}
 int choice=-1,cap=n+1,ways=1e9,tried=0;
 Vec rest;rest.reserve(candidates.size());
 std::vector<Options> opts;
 for(int p:candidates){
  if(p>n)break;
  if(p<=gap){
   std::vector<bool> vis(p);for(int x:h)vis[res(x,p)]=1;
   if(std::all_of(vis.begin(),vis.end(),[](bool b){return b;})){
    auto v=branch(h,p,best);Vec later;
    std::copy_if(candidates.begin(),candidates.end(),std::back_inserter(later),[&](int q){return q>p;});
    for(auto &c:v)betterdfs(c,later);
    return;
   }
   continue;
  }
  if(n>=2*target){
   auto ss=cutoff(h,p,best);
   if(ss.count<0)continue;
   if(ss.cap<=best){pruned++;return;}
   rest.push_back(p);tried++;
   if(ss.count<ways || (ss.count==ways && ss.cap<cap)){choice=p;ways=ss.count;cap=ss.cap;}
   continue;
  }
  if(tried>=width && n-target>95 && choice>=0){rest.push_back(p);continue;}
  Options opt(h,p,target);
  if(opt.ways<0)continue;
  protectSeed(h,opt,pre);
  if(!opt.ways){pruned++;return;}
  Vec keep;
  if(opt.force(h,keep)){
    forced++;components(keep,candidates);return;
  }
  rest.push_back(p);tried++;
  if(opt.ways<ways || (opt.ways==ways && opt.cap<cap)){choice=p;ways=opt.ways;cap=opt.cap;}
  opts.push_back(std::move(opt));
 }
 if(choice<0){record(h);return;}
 const long long before=eliminations;
 if(packCharge(h,opts,target,true) || packCharge(h,opts,target)){packed++;return;}
 if(fullCharge(h,opts,target)){dual++;return;}
 if(eliminations>before){
  reduced++;
  // Re-evaluate the exact legal intervals after budget-conditioned exclusions.
  const Options* chosen=nullptr;
  for(const auto& op:opts){
   Vec keep;
   if(op.force(h,keep)){forced++;components(keep,candidates);return;}
   if(!chosen || op.ways<chosen->ways || (op.ways==chosen->ways && op.cap<chosen->cap))chosen=&op;
  }
  if(chosen){
   choice=chosen->p;
   rest.erase(std::find(rest.begin(),rest.end(),choice));
   std::vector<Vec> children;
   for(int r=0;r<choice;r++)if(chosen->cost[r]){
    Vec c;c.reserve(n-chosen->cost[r]);
    for(int k=chosen->left[r];k<=chosen->right[r];k++)if(res(h[k],choice)!=r)c.push_back(h[k]);
    children.push_back(std::move(c));
   }
   std::sort(children.begin(),children.end(),[](auto&a, auto&b){return a.size()>b.size();});
   for(auto &c:children)if(int(c.size())>best)betterdfs(c,rest);
   return;
  }
 }
 rest.erase(std::find(rest.begin(),rest.end(),choice));
 auto v=branch(h,choice,best);for(auto&c:v)if(int(c.size())>best)betterdfs(c,rest);
}
int main(int argc,char**argv){
 if(argc!=10)return 2;
 std::ifstream seed(argv[9]);int sx,seedCount=0;
 while(seed>>sx){if(sx<0)return 2;if(sx>=int(seedSite.size()))seedSite.resize(sx+1);if(seedSite[sx])return 2;seedSite[sx]=1;seedCount++;}
 int radius=atoi(argv[8]);if(seedCount!=1017 || radius<0 || radius>=seedCount)return 2;
 requiredOverlap=seedCount-radius;
 gap=argc>1?atoi(argv[1]):18;int trials=argc>2?atoi(argv[2]):1000;
 for(int p=2;p<50000;p++){bool ok=1;for(int q:primes){if(q*q>p)break;if(p%q==0){ok=0;break;}}if(ok)primes.push_back(p);}
 auto nodes=wheel();std::cerr<<"wheel "<<nodes.size()<<" max "<<nodes[0].size()<<" span "<<nodes[0].back()<<"\n";
 for(int t=0;t<trials;t++){auto ix=t==0 ? 0 : rng()%std::min(nodes.size(),size_t(5));heuristic(nodes[ix],t);}
 if(argc>3 && atoi(argv[3])>0)beam(nodes,atoi(argv[3]));
 if(argc>4){int external=atoi(argv[4]);best=std::max(best,external);
  width=argc>5?atoi(argv[5]):10; if(argc>6){std::ifstream input(argv[6]); std::string line; int row=0;
  while(std::getline(input,line)){if(argc<=7 || row==atoi(argv[7])){Vec u;std::istringstream ss(line);int x;while(ss>>x)u.push_back(x);if(u.empty() || u.front()<0 || !std::is_sorted(u.begin(),u.end()) || std::adjacent_find(u.begin(),u.end(),[](int a,int b){return b<=a || b-a>gap;})!=u.end()){std::cerr<<"Invalid external host\n";return 2;}initTable(u);betterdfs(u,primes);std::cerr<<"DONE_ROW "<<row<<" size "<<u.size()<<" best "<<best<<" visits "<<visits<<" dual "<<dual<<"\n";}row++;}
 }else for(auto &u:nodes){initTable(u);betterdfs(u,primes);}
 }
 std::cerr<<"done best "<<best<<" visits "<<visits<<" pruned "<<pruned<<" dual "<<dual<<" packed "<<packed<<" budget_options "<<eliminations<<" used "<<reduced<<" overlap_cuts "<<overlapCuts<<" overlap_options "<<overlapOptions<<"\n";
}
