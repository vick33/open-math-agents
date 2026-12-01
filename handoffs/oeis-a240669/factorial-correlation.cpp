#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using I=std::int64_t;
std::array<int,3> signs(int n) {
  unsigned x=2*n, y=x, e3=0;
  while(y){y/=3;e3+=y;}
  int a=1-2*(std::popcount(x-std::popcount(x))&1);
  int b=1-2*(std::popcount(e3)&1);
  return {a,b,a*b};
}
int main(int argc,char** argv){
  if(argc!=3) return 2;
  int L=std::atoi(argv[1]),R=std::atoi(argv[2]);
  if(L<1||R<L||R>100000000) return 3;
  constexpr std::array<int,4> shifts{1,2,3,7};
  std::array<std::array<I,4>,3> acc{};
  std::array<std::array<int,3>,8> ring{};
  for(int n=L;n<=R+7;n++){
    auto s=signs(n);
    for(int j=0;j<4;j++){
      int prev=n-shifts[j];
      if(prev<L||prev>R) continue;
      for(int a=0;a<3;a++)acc[a][j]+=s[a]*ring[prev%8][a];
    }
    ring[n%8]=s;
  }
  for(const auto& row:acc)for(I val:row)std::cout<<val<<" ";
  std::cout<<"\n";
}
