#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <vector>
using U = uint32_t;
using Wide = uint64_t;
constexpr U primes[] = {2,3,5,7,11,13,17,19,23,29,31,37};
constexpr U cells = 1u << 12;
struct Census {
  std::vector<U> counts = std::vector<U>(24*cells);
  std::array<U,cells> first{};
  void observe(U n, U mask) {
    ++counts[(n%24)*cells + mask];
    if (!first[mask]) first[mask] = n;
  }
  void save(const std::string& path) const {
    std::ofstream out(path,std::ios::binary);
    out.write(reinterpret_cast<const char*>(counts.data()),counts.size()*sizeof(U));
    out.write(reinterpret_cast<const char*>(first.data()),first.size()*sizeof(U));
    if (!out) std::exit(1);
  }
};

template<U p> constexpr U radix() {
  U r=p;
  while(r<=65535/p) r*=p;
  return r;
}
template<U p> void add(std::vector<U>& masks,U start,U count,U bit) {
  constexpr U R=radix<p>();
  static const auto digits=[]{
    std::array<U,R> table{};
    for(U i=1;i<R;i++) table[i]=table[i/p]+i%p;
    return table;
  }();
  for(U j=0;j<count;j++) {
    U x=2*(start+j);
    U y=x/R;
    U sum=digits[x%R]+digits[y%R]+digits[y/R];
    U exponent=(x-sum)/(p-1);
    masks[j]|=(std::popcount(exponent)%2u)<<bit;
  }
}
void scan(U lo,U hi,Census& census) {
  constexpr U block=8192;
  std::vector<U> masks(block);
  for(U s=lo;s<=hi;s+=block) {
    U count=std::min(block,hi-s+1);
    std::fill_n(masks.begin(),count,0);
    add<2>(masks,s,count,0); add<3>(masks,s,count,1); add<5>(masks,s,count,2);
    add<7>(masks,s,count,3); add<11>(masks,s,count,4); add<13>(masks,s,count,5);
    add<17>(masks,s,count,6); add<19>(masks,s,count,7); add<23>(masks,s,count,8);
    add<29>(masks,s,count,9); add<31>(masks,s,count,10); add<37>(masks,s,count,11);
    for(U j=0;j<count;j++) census.observe(s+j,masks[j]);
  }
}

int main(int argc,char** argv) {
  if(argc!=4) return 2;
  U lo=std::stoul(argv[1]), hi=std::stoul(argv[2]);
  if(lo<1 || hi<lo || hi>100000000) return 3;
  Census census;
  scan(lo,hi,census);
  census.save(argv[3]);
}
