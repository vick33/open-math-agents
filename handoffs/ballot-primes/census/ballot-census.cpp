#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
#include "gaston-segment-sieve.cpp"
#include "gaston-prime-interval-retry.cpp"
#include "gaston-ballot-height-retry.cpp"
#include "beauty-ballot-reverse.cpp"
using U=uint64_t;
struct Totals {
  U pi=0,good=0;array<array<U,40>,40> h{};
  void add(U n,int e){++pi;if(e>=0){++good;++h[64-__builtin_clzll(n)][e];}}
  void absorb(const Totals& other){pi+=other.pi;good+=other.good;for(int l=1;l<40;l++)for(int e=0;e<40;e++)h[l][e]+=other.h[l][e];}
};
int literal(U n) {
  int h=0;
  while(n){h+=(n&1)?1:-1;if(h<0)return -1;n>>=1;}return h;
}
int main(int argc,char**argv){
  if(argc!=3)return 2;
  for(U i=1;i<=200000;i++) if(literal(i)!=ballot_height(i)||literal(i)!=reverse_ballot_height(i)){cerr<<"mismatch "<<i<<endl;return 3;}
  mt19937_64 rng(350577);
  for(unsigned i=0;i<200000;i++){U n=1+rng()%100000000000ull;if(literal(n)!=ballot_height(n)||literal(n)!=reverse_ballot_height(n)){cerr<<"mismatch "<<n<<endl;return 4;}}
  const U limit=stoull(argv[1]); const bool odd=stoi(argv[2]);
  if(limit>100000000000ull||limit<2)return 2;
  vector<unsigned> base,oddBase;unsigned top=1;while(U(top)*top<=limit)++top;
  vector<bool> ok(top+1,true);
  for(unsigned i=2;i<=top;i++)if(ok[i]){
    base.push_back(i);if(i>2)oddBase.push_back(i);for(U j=U(i)*i;j<=top;j+=i)ok[j]=false;
  }
  set<U> cuts{limit};
  for(U i=2;i<=limit;i*=2)cuts.insert(i);
  for(U i=10;i<=limit;i*=10)cuts.insert(i);
  Totals tot;U first=2;
  for(U last:cuts) {
    constexpr U block=1<<20;
    const int blocks=(last-first+block)/block;
    vector<Totals> stats(omp_get_max_threads());
    #pragma omp parallel for schedule(dynamic)
    for(int j=0;j<blocks;j++){
      auto& s=stats[omp_get_thread_num()];U lo=first+block*j,hi=min(last,lo+block-1);
      if(odd){auto primes=prime_interval(lo,hi,oddBase);for(U p:primes)s.add(p,ballot_height(p));}
      else{vector<uint8_t> v;sieve_segment(lo,hi+1,base,v);for(size_t k=0;k<v.size();k++)if(v[k])s.add(lo+k,reverse_ballot_height(lo+k));}
    }
    for(auto& s:stats)tot.absorb(s);
    cout<<last<<" "<<tot.pi<<" "<<tot.good;
    for(int l=1;l<40;l++)for(int e=0;e<40;e++)if(tot.h[l][e])cout<<" "<<l<<":"<<e<<":"<<tot.h[l][e];
    cout<<endl;first=last+1;
  }
}
