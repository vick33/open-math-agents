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
  std::vector<U> counts{1};
  for(int L=1;L<=lim;L++){
    U n=2*counts.size();
    std::vector<U> current(n);
    for(U j=0;j<counts.size();j++)
      for(U digit=1;digit<=9;digit++)
        current[(10*j+digit)%n]+=counts[j];
    emit(L,current);counts.swap(current);
  }
}
