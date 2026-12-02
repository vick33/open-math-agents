// Independent element-by-element reference checks for the optimised bounds.
#define main archived_search_main
#include "cluster-high6.cpp"
#undef main
#include <cassert>
#include <set>
#include <string>

std::vector<Vec> reference_components(const Vec& host,int prime,int residue) {
  std::vector<Vec> blocks;
  for (int x:host) {
    if (x%prime==residue) continue;
    if (blocks.empty() || x-blocks.back().back()>gap) blocks.push_back({});
    blocks.back().push_back(x);
  }
  return blocks;
}

bool can_survive(const Vec& host,const Vec& tested,int at,int target) {
  if ((int)host.size()<target) return false;
  if (at==(int)tested.size()) return true;
  int p=tested[at];
  for (int r=0;r<p;r++) {
    for (const Vec& h:reference_components(host,p,r))
      if (can_survive(h,tested,at+1,target)) return true;
  }
  return false;
}

int main() {
  std::mt19937 gen(9753121);
  int cases=0, options_tested=0, union_tests=0, charge_tests=0, cuts=0;
  for(int iteration=0;iteration<60000;iteration++) {
    gap=2+gen()%10;
    int n=9+gen()%58, target=n/2+1+gen()%(n-n/2);
    Vec host{int(gen()%19)};
    while((int)host.size()<n) host.push_back(host.back()+1+gen()%gap);
    std::vector<Options> opts;
    Vec tested;
    for(int p:Vec{3,5,7,11,13,17,19,23,29,31}) {
      if(p<=gap || p>n) continue;
      Options opt(host,p,target);
      std::set<int> residues,support;
      for(int x:host)residues.insert(x%p);
      if((int)residues.size()<p) {assert(opt.ways==-1);continue;}
      int largest=0,ways=0,smallest_cost=n;
      std::vector<std::set<int>> deleted(p);
      for(int r=0;r<p;r++) {
        for(const auto& block:reference_components(host,p,r)){
          largest=std::max(largest,int(block.size()));
          if((int)block.size()<target)continue;
          ways++;smallest_cost=std::min(smallest_cost,n-int(block.size()));
          assert(opt.cost[r]==n-int(block.size()));
          Vec recovered;
          for(int i=opt.left[r];i<=opt.right[r];i++)
            if(host[i]%p!=r)recovered.push_back(host[i]);
          assert(recovered==block);
          std::set<int> retained(block.begin(),block.end());
          for(int x:host)if(!retained.count(x))deleted[r].insert(x);
          support.insert(block.begin(),block.end());
        }
      }
      assert(opt.ways==ways && opt.cap==largest && opt.mincost==smallest_cost);
      auto coarse=cutoff(host,p,target-1);
      assert(coarse.count==ways && coarse.cap==largest);
      options_tested++;
      if(!ways)continue;
      Vec kept;bool changed=opt.force(host,kept);
      assert(kept==Vec(support.begin(),support.end()) && changed==(support.size()<host.size()));
      Vec weight(n);
      constexpr int scale=8192;
      opt.addCharges(host,weight,scale);
      for(int i=0;i<n;i++) {
        int wanted=0;
        for(int r=0;r<p;r++)if(deleted[r].count(host[i])) {
          int cost=deleted[r].size();
          wanted=std::max(wanted,(smallest_cost*scale+cost-1)/cost);
        }
        assert(weight[i]==wanted);
      }
      union_tests++;
      if(tested.size()<5){tested.push_back(p);opts.push_back(std::move(opt));}
    }
    if(tested.size()>=2){
      charge_tests++;
      if(fullCharge(host,opts,target)){cuts++;assert(!can_survive(host,tested,0,target));}
    }
    cases++;
  }
  assert(cuts>50);
  std::cout<<"hosts "<<cases<<", obstructing-prime options "<<options_tested
           <<", forced-union and individual charge checks "<<union_tests
           <<", joint-charge tests "<<charge_tests<<", independent exhaustive replays of positive prunes "<<cuts<<"\n";
}
