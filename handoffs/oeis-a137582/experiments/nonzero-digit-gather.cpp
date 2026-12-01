#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint64_t;
using Big=__uint128_t;
void emit(int L,const std::vector<U>& v){
  auto it=std::max_element(v.begin(),v.end());
  Big total=0,target=1;
  for(U x:v)total+=x;
  for(int j=0;j<L;j++)target*=9;
  if(total!=target)std::exit(2);
  std::cout<<L<<" "<<*it<<" "<<(it-v.begin())<<" "<<v[0]<<" "<<std::count(v.begin(),v.end(),*it)<<"\n";
}

int main(int argc,char** argv){
  int lim=argc>1?std::stoi(argv[1]):27;
  if(lim<1||lim>27)return 1;
  std::vector<U> v{1};
  for(int L=1;L<=lim;L++){
    U m=v.size(),mask=m-1,inv=1;
    for(int j=0;j<6;j++)inv*=2-5*inv;
    std::vector<U> next(2*m);
    auto at=[&](U t){return v[(inv*t)&mask];};
    U even=at(-1)+at(-2)+at(-3)+at(-4);
    for(U t=0;t<m;t++){
      U add=at(t);
      next[2*t]=even;
      next[2*t+1]=even+add;
      even+=add;
      even-=at(t-4);
    }
    emit(L,next);v.swap(next);
  }
}
