// Positive, coprime ordered squareful sums.
#include <cuda_runtime.h>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <random>
#include <stdexcept>
#include <vector>
#include "gaston-squarefuls.cpp"
#include "beauty-locally-powerful.cpp"
using U=uint64_t;
void ck(cudaError_t x){if(x!=cudaSuccess)throw std::runtime_error(cudaGetErrorString(x));}
__device__ unsigned lower(const U* a,unsigned n,U v){
  unsigned lo=0;while(lo<n){unsigned m=(lo+n)/2;if(a[m]<v)lo=m+1;else n=m;}return lo;
}
__global__ void sum_pairs(const U* a,const unsigned* rad,unsigned n,U lo,U hi,unsigned* counts){
  unsigned i=blockIdx.x;
  if(i>=n||a[i]*2>=hi)return;
  U x=a[i];unsigned start=max(i,lower(a,n,lo>x?lo-x:0)),end=lower(a,n,hi-x);
  for(unsigned j=start+threadIdx.x;j<end;j+=blockDim.x)
    { unsigned u=rad[i], v=rad[j]; while(v){unsigned r=u%v;u=v;v=r;} if(u==1)atomicAdd(counts+(x+a[j]-lo),i==j?1u:2u); }
}
int main(int argc,char**argv){
  if(argc!=4)return 2;
  U limit=std::stoull(argv[1]),step=std::stoull(argv[2]),begin=std::stoull(argv[3]);
  if(limit>1000000000000ull||!step||step>50000000||begin>limit)return 2;
  auto list=squarefuls(limit); std::vector<unsigned> radicals; for(auto val:list){U x=val;unsigned r=1;for(U p=2;p*p<=x;++p)if(x%p==0){r*=p;while(x%p==0)x/=p;}if(x>1)r*=x;radicals.push_back(r);} unsigned* gr;ck(cudaMalloc(&gr,sizeof(unsigned)*radicals.size()));ck(cudaMemcpy(gr,radicals.data(),sizeof(unsigned)*radicals.size(),cudaMemcpyHostToDevice));
  for(U i=1;i<=std::min<U>(limit,100000);i++)
    if(std::binary_search(list.begin(),list.end(),i)!=locally_powerful(i,1))return 3;
  U* ga;unsigned* gh;ck(cudaMalloc(&ga,sizeof(U)*list.size()));ck(cudaMalloc(&gh,step*sizeof(unsigned)));
  ck(cudaMemcpy(ga,list.data(),sizeof(U)*list.size(),cudaMemcpyHostToDevice));std::vector<unsigned> h(step);
  std::cerr<<"positive powerful "<<list.size()<<std::endl;
  for(U lo=begin;lo<=limit;lo+=step){
    U hi=std::min<U>(limit+1,lo+step);size_t size=hi-lo;
    ck(cudaMemset(gh,0,size*sizeof(unsigned)));
    unsigned rows=std::lower_bound(list.begin(),list.end(),(hi+1)/2)-list.begin();
    if(rows)sum_pairs<<<rows,128>>>(ga,gr,list.size(),lo,hi,gh);
    ck(cudaGetLastError());ck(cudaMemcpy(h.data(),gh,size*sizeof(unsigned),cudaMemcpyDeviceToHost));
    std::vector<U> hist;unsigned peak=0;U first=lo,hash=0;
    for(size_t j=0;j<size;j++){
      unsigned v=h[j];if(v>=list.size()+1)throw std::logic_error("bound");
      if(hist.size()<=v)hist.resize(v+1);
      ++hist[v];hash=hash*1000000007ull+v;
      if(v>peak){peak=v;first=lo+j;}
    }
    std::cout<<lo<<" "<<hi<<" "<<peak<<" "<<first<<" "<<hash;
    for(size_t j=0;j<hist.size();j++)if(hist[j])std::cout<<" "<<j<<":"<<hist[j];
    std::cout<<std::endl;
  }
}
