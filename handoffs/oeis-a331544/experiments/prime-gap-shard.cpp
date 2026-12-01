#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <tuple>
#include <vector>
#include <map>
#include <string>
using namespace std;
using U=uint64_t;
#ifdef GASTON
#include "gaston-prime-interval-retry.cpp"
#else
#include "beauty-prime-greedy-cuts-retry.cpp"
vector<U> prime_interval(U lo,U hi,const vector<unsigned>& base){
  // Mark from the first multiple on a full byte sieve. Only residues coprime to 30 are emitted above 5.
  vector<uint8_t> composite(hi-lo+1);
  for(unsigned p:base){
    if(p<7)continue;
    U square=U(p)*p;
    if(square>hi)break;
    U first=std::max(square,lo+(p-lo%p)%p);
    for(U t=first;t<=hi;t+=p)composite[t-lo]=1;
  }
  vector<U> out;
  for(unsigned p:{2u,3u,5u})if(lo<=p&&p<=hi)out.push_back(p);
  static constexpr unsigned residues[]={1,7,11,13,17,19,23,29};
  for(U block=(lo/30)*30;block<=hi;block+=30)
    for(unsigned r:residues){U x=block+r;if(x>=7&&lo<=x&&x<=hi&&!composite[x-lo])out.push_back(x);}
  return out;
}
#endif
struct Profile{
  U size=0,prefix=0,suffix=0;map<unsigned,U> hist;
  void add(bool b){
    if(b){if(size==prefix)prefix++;suffix++;}
    else if(suffix){hist[suffix]++;suffix=0;}
    size++;
  }
  void finish(){if(suffix)hist[suffix]++;}
  void print(){
    cout<<size<<" "<<prefix<<" "<<suffix<<" "<<hist.size();
    for(auto [k,v]:hist)cout<<" "<<k<<" "<<v;
    cout<<"\n";
  }
};
int main(int argc,char** argv){
  if(argc!=3)return 2;
  U lo=stoull(argv[1]),hi=stoull(argv[2]);
  if(lo>hi||hi>10000000000ull||hi-lo>20000000)return 3;
  vector<unsigned> base;vector<bool> flags(100001,false);
  for(U i=2;i*i<=hi;i++)if(!flags[i]){base.push_back(i);for(U j=i*i;j<flags.size();j+=i)flags[j]=true;}
#ifdef GASTON
  if(!base.empty() && base.front()==2)base.erase(base.begin());
#endif
  auto P=prime_interval(lo,hi,base);
  if(!is_sorted(P.begin(),P.end())||adjacent_find(P.begin(),P.end())!=P.end())return 4;
  Profile weak,strictp;U ties=0,allxor=0,allsum=0;
  for(U x:P){allxor^=x;allsum+=x;}
  for(size_t j=2;j<P.size();j++){
    U a=P[j-1]-P[j-2],b=P[j]-P[j-1];
    strictp.add(a>=b);weak.add(a>b);ties+=a==b;
  }
  strictp.finish();weak.finish();
#ifndef GASTON
  for(auto [prof,which]:{make_pair(&strictp,true),make_pair(&weak,false)}){
    U cuts=0;
    for(auto [len,num]:prof->hist)cuts+=((len+1)/2)*num;
    if(cuts!=U(greedy_cuts(P,which)))return 5;
  }
#endif
  cout<<P.size()<<" "<<ties<<" "<<allxor<<" "<<allsum;
  for(size_t j=0;j<min<size_t>(2,P.size());j++)cout<<" "<<P[j];
  for(size_t j=P.size()>2?P.size()-2:0;j<P.size();j++)cout<<" "<<P[j];
  cout<<"\n";strictp.print();weak.print();
}
