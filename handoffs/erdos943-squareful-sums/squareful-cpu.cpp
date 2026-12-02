// Build powerful numbers by their prime-power factors; enumerate ordered pairs in CPU tiles.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <omp.h>
#include <numeric>
#include "beauty-locally-powerful.cpp"
using U=uint64_t;
std::vector<unsigned> primes;
std::vector<U> terms;
void products(U sofar,size_t start,U limit){
  terms.push_back(sofar);
  for(size_t j=start;j<primes.size();++j){U p=primes[j],max=limit/sofar;if(p>max/p)break;
    for(U t=p*p;;){products(sofar*t,j+1,limit);if(t>max/p)break;t*=p;}}
}
int main(int argc,char**argv){
 if(argc!=4)return 2;U limit=std::stoull(argv[1]),step=std::stoull(argv[2]),begin=std::stoull(argv[3]);
 if(limit>1000000000000ull||!step||step>50000000||begin>limit)return 2;
 unsigned top=1;while(U(top)*top<=limit)++top;std::vector<bool> sieve(top+1,true);
 for(unsigned i=2;i<=top;i++)if(sieve[i]){primes.push_back(i);for(U j=U(i)*i;j<=top;j+=i)sieve[j]=false;}
 terms.push_back(0);products(1,0,limit);std::sort(terms.begin(),terms.end());
 if(std::adjacent_find(terms.begin(),terms.end())!=terms.end())return 3;
 for(U i=1;i<=std::min<U>(limit,100000);i++)if(std::binary_search(terms.begin(),terms.end(),i)!=locally_powerful(i,1))return 3;
 // Independent exact test of the primitive-gcd criterion on positive summands.
 for(U g=1;g<=127;g++)for(U u=1;u<=800;u++)for(U v=1;v<8;v++)if(std::gcd(u,v)==1){
   if((locally_powerful(g*u,1)&&locally_powerful(g*v,1))!=(locally_powerful(g,1)&&locally_powerful(u,g)&&locally_powerful(v,g)))return 4;}
 std::cerr<<"powerful including zero "<<terms.size()<<std::endl;
 U blocks=(limit-begin)/step+1;
 #pragma omp parallel for schedule(dynamic)
 for(U k=0;k<blocks;k++){
  U lo=begin+k*step,hi=std::min<U>(limit+1,lo+step);std::vector<unsigned> h(hi-lo);
  size_t left=terms.size(),right=terms.size();
  for(U x:terms){if(x>=hi)break;while(left&&x+terms[left-1]>=lo)--left;while(right&&x+terms[right-1]>=hi)--right;
    for(size_t j=left;j<right;++j)++h[x+terms[j]-lo];}
  std::vector<U> hist;unsigned peak=0;U first=0,hash=0;
  for(size_t j=0;j<h.size();j++){unsigned v=h[j];if(hist.size()<=v)hist.resize(v+1);++hist[v];hash=hash*1000000007ull+v;
    if(v>peak){peak=v;first=lo+j;}}
  #pragma omp critical
  {std::cout<<lo<<" "<<hi<<" "<<peak<<" "<<first<<" "<<hash;for(size_t j=0;j<hist.size();j++)if(hist[j])std::cout<<" "<<j<<":"<<hist[j];std::cout<<std::endl;}
 }
}
