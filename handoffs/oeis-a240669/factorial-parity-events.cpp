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

Wide legendre(Wide x,U p) {
  Wide ans=0;
  while(x){x/=p;ans+=x;}
  return ans;
}
void scan(U lo,U hi,Census& census) {
  // For each slab, count all crossed multiples of each prime power between consecutive even arguments.
  constexpr U slab=8192;
  std::array<Wide,12> exponent{};
  for(U i=0;i<12;i++) exponent[i]=legendre(2ull*(lo-1),primes[i]);
  std::vector<U> masks(slab);
  std::vector<unsigned char> delta(slab);
  for(U start=lo; start<=hi; start+=slab) {
    U count=std::min(slab,hi-start+1);
    std::fill_n(masks.begin(),count,0);
    for(U i=0;i<12;i++) {
      std::fill_n(delta.begin(),count,0);
      U p=primes[i];
      for(Wide power=p;power<=2ull*(start+count-1);power*=p) {
        Wide multiple=(2ull*(start-1)/power+1)*power;
        for(;multiple<=2ull*(start+count-1);multiple+=power)
          ++delta[(multiple+1)/2-start];
      }
      for(U j=0;j<count;j++) {
        exponent[i]+=delta[j];
        masks[j]|=(std::popcount(exponent[i])%2u)<<i;
      }
    }
    for(U j=0;j<count;j++) census.observe(start+j,masks[j]);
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
