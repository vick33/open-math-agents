// Threshold feasibility for connected subsets of a wheel. Extract exact components from
// sorted occurrence lists, then verify the cost of each deletion option by integer arithmetic.
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <omp.h>
using V=std::vector<int>;
using U=uint64_t;
struct Option{int residue,lo,end,cost;}; // half-open source interval
struct Group{int id,mincost;std::vector<Option> options;};
static V primes;
static int target,gap;
static V normal(const V& a){
    V x,y;for(int u:a)x.push_back(u-a.front());for(auto j=a.rbegin();j!=a.rend();++j)y.push_back(a.back()-*j);return std::min(x,y);
}
static std::vector<V> parts(const V& a){
    std::vector<V> out;size_t lo=0;
    for(size_t i=1;i<=a.size();++i)if(i==a.size()||a[i]-a[i-1]>gap){
        if(i-lo>=size_t(target))out.emplace_back(a.begin()+lo,a.begin()+i);
        lo=i;
    }
    return out;
}
static void shard(V const& x,std::set<V>& leaves,int at,int limit){
    if(at==limit){leaves.insert(normal(x));return;}
    int p=primes[at];V count(p);for(int a:x)++count[a%p];
    if(std::find(count.begin(),count.end(),0)!=count.end()){shard(x,leaves,at+1,limit);return;}
    for(int r=0;r<p;++r){
        V kept;for(int a:x)if(a%p!=r)kept.push_back(a);
        for(auto& c:parts(kept))shard(c,leaves,at+1,limit);
    }
}
struct Work{
    V values;std::vector<std::vector<uint16_t>> rem;
    std::atomic<U> nodes{0},charges{0},unionCuts{0};std::atomic<bool> found{false};
    explicit Work(V v):values(std::move(v)),rem(primes.size()){
        for(size_t k=0;k<primes.size();++k)for(int x:values)rem[k].push_back(x%primes[k]);
    }
    bool group(const V& h,int id,const std::vector<uint8_t>& split,Group& out,V& cover){
        int n=h.size(),p=primes[id];V off(p+1);
        for(int x:h)off[rem[id][x]+1]++;
        for(int r=0;r<p;++r)if(!off[r+1])return false;
        std::partial_sum(off.begin(),off.end(),off.begin());
        V cursor=off,occ(n);
        for(int i=0;i<n;++i)occ[cursor[rem[id][h[i]]]++]=i;
        out.id=id;out.mincost=n;cover.assign(n+1,0);
        for(int r=0;r<p;++r){
            int lo=0,start=off[r];
            for(int t=off[r];t<=off[r+1];++t){
                int end=t==off[r+1]?n:occ[t];
                if(end!=n && !split[end])continue;
                int kept=(end-lo)-(t-start);
                if(kept>=target){
                    out.options.push_back({r,lo,end,n-kept});
                    out.mincost=std::min(out.mincost,n-kept);cover[lo]++;cover[end]--;
                    for(int j=start;j<t;++j){int k=occ[j];cover[k]--;cover[k+1]++;}
                }
                lo=end+1;start=t+1;
            }
        }
        std::partial_sum(cover.begin(),cover.end(),cover.begin());return true;
    }
    bool dual(const V&h,const std::vector<Group>&groups){
        int n=h.size(),b=n-target,scale=4096;if(b<1||b>95||groups.size()<2)return false;
        V order(groups.size());std::iota(order.begin(),order.end(),0);
        std::sort(order.begin(),order.end(),[&](int a,int c){
            auto&x=groups[a];auto&y=groups[c];
            U aa=x.options.size()*U(primes[y.id]),cc=y.options.size()*U(primes[x.id]);
            return aa!=cc?aa<cc:x.id<y.id;
        });
        V load(n),cumulative;long long demand=0;
        for(int j:order){
            auto&g=groups[j];V extra(n),byResidue(primes[g.id]);
            for(auto&op:g.options){
                int w=(scale*g.mincost+op.cost-1)/op.cost;
                byResidue[op.residue]=w;
                for(int i=0;i<op.lo;++i)extra[i]=std::max(extra[i],w);
                for(int i=op.end;i<n;++i)extra[i]=std::max(extra[i],w);
            }
            for(int i=0;i<n;++i)load[i]+=std::max(extra[i],byResidue[rem[g.id][h[i]]]);
            demand+=scale*g.mincost;
            cumulative=load;
            std::nth_element(cumulative.begin(),cumulative.begin()+b,cumulative.end(),std::greater<int>());
            if(std::accumulate(cumulative.begin(),cumulative.begin()+b,0LL)<demand)return true;
        }
        return false;
    }
    void visit(const V&h,const V& ids,int depth=0){
        int n=h.size();if(n<target||found)return;++nodes;
        std::vector<uint8_t> split(n);for(int i=1;i+1<n;++i)split[i]=(values[h[i+1]]-values[h[i-1]]>gap);
        V next,cover;std::vector<Group> groups;int choice=-1;
        for(int id:ids){
            if(primes[id]>n)break;
            if(n-target>95 && groups.size()>=10){next.push_back(id);continue;}
            Group g;if(!group(h,id,split,g,cover))continue;
            if(g.options.empty())return;
            if(std::find(cover.begin(),cover.begin()+n,0)!=cover.begin()+n){
                ++unionCuts;V part;
                for(int i=0;i<n;++i)if(cover[i]){
                    if(!part.empty() && values[h[i]]-values[part.back()]>gap){visit(part,ids,depth);part.clear();}
                    part.push_back(h[i]);
                }
                visit(part,ids,depth);return;
            }
            next.push_back(id);
            if(choice<0 || g.options.size()<groups[choice].options.size() ||
               (g.options.size()==groups[choice].options.size() && g.mincost>groups[choice].mincost))choice=groups.size();
            groups.push_back(std::move(g));
        }
        if(choice<0){found=true;return;}
        if(dual(h,groups)){++charges;return;}
        const Group&g=groups[choice];
        next.erase(std::find(next.begin(),next.end(),g.id));
        #pragma omp taskgroup
        for(auto &op:g.options){
            V child;
            for(int i=op.lo;i<op.end;++i)if(rem[g.id][h[i]]!=op.residue)child.push_back(h[i]);
            if(int(child.size())!=n-op.cost)throw std::runtime_error("cost mismatch");
            if(depth<7 && g.options.size()>1){
                #pragma omp task firstprivate(child,next,depth)
                visit(child,next,depth+1);
            } else visit(child,next,depth+1);
        }
    }
};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    gap=std::stoi(argv[2]);target=std::stoi(argv[3]);int pre=std::stoi(argv[4]);
    std::ifstream input(argv[1]);if(!input)return 3;
    std::vector<V> roots;std::string line;int maxn=0;
    while(std::getline(input,line)){
        std::istringstream read(line);V h;int x;while(read>>x)h.push_back(x);
        if(h.empty()||h.size()>=2*size_t(target))throw std::runtime_error("domain");
        for(size_t i=1;i<h.size();++i)if(h[i]<=h[i-1]||h[i]-h[i-1]>gap)throw std::runtime_error("invalid spacing");
        maxn=std::max(maxn,int(h.size()));roots.push_back(std::move(h));
    }
    for(int p=2;p<=maxn;++p){bool prime=true;for(int d=2;d*d<=p;++d)if(p%d==0)prime=false;if(prime)primes.push_back(p);}
    int upto=std::upper_bound(primes.begin(),primes.end(),pre)-primes.begin();
    if(pre<gap)throw std::runtime_error("unhandled consecutive deletions");
    std::set<V> normalized;
    for(auto& r:roots)shard(r,normalized,0,upto);
    std::vector<V> pool(normalized.begin(),normalized.end());
    std::sort(pool.begin(),pool.end(),[](auto&a,auto&b){return a.size()>b.size();});
    std::cout<<"roots "<<roots.size()<<" threshold "<<target<<" pre-sieved through "<<pre<<" subproblems "<<pool.size()<<std::endl;
    U nodes=0,charges=0,unionCuts=0;int completed=0,found=0;
    #pragma omp parallel for schedule(dynamic)
    for(size_t i=0;i<pool.size();++i){
        Work w(pool[i]);V h(pool[i].size()),ids;
        std::iota(h.begin(),h.end(),0);for(int j=upto;j<int(primes.size())&&primes[j]<=int(h.size());++j)ids.push_back(j);
        w.visit(h,ids);
        #pragma omp critical(result)
        { nodes+=w.nodes;charges+=w.charges;unionCuts+=w.unionCuts;found+=w.found;
          if(++completed%100==0)std::cerr<<"done "<<completed<<"/"<<pool.size()<<" nodes "<<nodes<<std::endl; }
    }
    std::cout<<"complete "<<completed<<" positive "<<found<<" nodes "<<nodes<<" weighted exclusions "<<charges<<" forced reductions "<<unionCuts<<std::endl;
}
