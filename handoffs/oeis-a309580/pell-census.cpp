// Count Pell period zeros by the rank-order formula; test against direct recurrence.
// Compile: c++ -std=c++17 -O3 -Wall -Wextra pell-census.cpp -o pell-census
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using u64=std::uint64_t;
struct Pair { u64 x,y; };
Pair multiply(Pair a, Pair b, u64 mod) {
  return {(a.x*b.x+2*a.y*b.y)%mod,(a.x*b.y+a.y*b.x)%mod};
}
Pair power_unit(int t,int p) {
  Pair a{1,1}, out{1,0};
  while(t>0) {
    if(t%2) out=multiply(out,a,p);
    a=multiply(a,a,p);
    t/=2;
  }
  return out;
}
int rank_exponent(int p) {
  int leg=(p%8==1 || p%8==7)?1:-1;
  int t=p-leg;
  while(t%2==0) t/=2;
  Pair a=power_unit(t,p);
  int e=0;
  while(a.y!=0) { a=multiply(a,a,p); ++e; assert(e<31); }
  return e;
}
int brute(int m) {
  int a=0,b=1% m,z=0;
  do { z+=(a==0); int next=(2*b+a)%m; a=b; b=next; } while(a!=0 || b!=1%m);
  return z;
}
int main(int argc,char** argv) {
  int limit=argc>1?std::atoi(argv[1]):10000000;
  assert(limit>=1000 && limit<=100000000);
  std::vector<std::uint8_t> v(limit+1), w(limit+1);
  std::vector<bool> composite(limit+1);
  std::array<int,5> primes{},all{},odd{};
  primes[1]=1;
  for(int p=3;p<=limit;p+=2) {
    if(composite[p]) continue;
    if(p<=limit/p) for(int j=p*p;j<=limit;j+=2*p) composite[j]=true;
    int a=rank_exponent(p),b=a+(a==0?2:(a==1?0:1));
    ++primes[1<<(b-a)];
    for(int j=p;j<=limit;j+=p) {
      v[j]=std::max<int>(v[j],a); w[j]=std::max<int>(w[j],b);
    }
  }
  int checked=0;
  for(int m=1;m<=limit;m++) {
    int k=__builtin_ctz((unsigned)m);
    int z=1<<(std::max<int>(k,w[m])-std::max<int>(k,v[m]));
    assert(z==1 || z==2 || z==4);
    ++all[z]; if(m%2) ++odd[z];
    if(m<=4000 || (m%131071==0 && m<=1000000)) {
      assert(z==brute(m)); ++checked;
    }
  }
  auto trip=[](const auto &a) {std::cout<<"["<<a[1]<<","<<a[2]<<","<<a[4]<<"]";};
  std::cout<<"{\"limit\":"<<limit<<",\"order\":[1,2,4],\"prime\":";
  trip(primes); std::cout<<",\"all\":";trip(all);std::cout<<",\"odd\":";trip(odd);
  std::cout<<",\"direct_checks\":"<<checked<<"}\n";
}
