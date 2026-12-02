// Verify digit-prefix cones in bases three and four for primes at decade cutoffs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <omp.h>
#include "gaston-prime-interval-retry.cpp"
#include "gaston-segment-sieve.cpp"
using U=uint64_t;
std::array<int,4> order={1,0,2,3};
bool lower(U n,int b){
 std::array<int,4> a{};while(n){int x=n%b;n/=b;++a[x];for(int j=1;j<b;j++)if(a[order[j-1]]<a[order[j]])return false;}return true;
}
bool high(U n,int b){
 std::vector<int> digits;std::array<int,4> h{};
 do{int x=n%b;digits.push_back(x);++h[x];n/=b;}while(n);
 std::reverse(digits.begin(),digits.end());
 for(int x:digits){for(int j=1;j<b;j++)if(h[order[j-1]]<h[order[j]])return false;--h[x];}
 return true;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;U limit=std::stoull(argv[1]);int mode=atoi(argv[2]);
 std::vector<unsigned> primes={2},odd;
 for(unsigned p=3;U(p)*p<=limit;p+=2){bool ok=true;for(unsigned q:primes){if(q*q>p)break;if(p%q==0){ok=false;break;}}
  if(ok){primes.push_back(p);odd.push_back(p);}}
 for(U n=1;n<50000;n++)for(int b:{3,4})if(lower(n,b)!=high(n,b))return 3;
 U start=2,pi=0,three=0,four=0;
 for(U cut=10;cut<=limit;cut*=10){
  U P=0,A=0,B=0;constexpr U block=1<<20;
  #pragma omp parallel for reduction(+:P,A,B) schedule(dynamic)
  for(U lo=start;lo<=cut;lo+=block){
   U hi=std::min<U>(cut,lo+block-1);
   if(mode){for(U p:prime_interval(lo,hi,odd)){++P;A+=lower(p,3);B+=lower(p,4);}}
   else{std::vector<uint8_t> v;sieve_segment(lo,hi+1,primes,v);for(size_t i=0;i<v.size();i++)if(v[i]){++P;A+=high(lo+i,3);B+=high(lo+i,4);}}
  }
  pi+=P;three+=A;four+=B;std::cout<<cut<<" "<<pi<<" "<<three<<" "<<four<<std::endl;start=cut+1;
 }
}
