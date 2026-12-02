// Independent ordered-pair census using complete prime support instead of gcd.
#include <cuda_runtime.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=uint64_t;
struct Support { unsigned mask, p, q; };
struct Term { U value; Support support; };
std::vector<unsigned> primes;
std::vector<Term> terms;
void products(U value,Support f,unsigned first,U limit){
    terms.push_back({value,f});
    U cap=limit/value;
    for(unsigned j=first;j<primes.size();++j){
        U p=primes[j];
        if(p>cap/p)break;
        Support g=f;
        if(j<32)g.mask|=1u<<j;
        else if(!g.p)g.p=p;
        else if(!g.q)g.q=p;
        else throw std::logic_error("third large prime exceeds the square root of the input limit");
        for(U t=p*p;;){
            products(value*t,g,j+1,limit);
            if(t>cap/p)break;
            t*=p;
        }
    }
}
void ok(cudaError_t x){if(x!=cudaSuccess)throw std::runtime_error(cudaGetErrorString(x));}
__device__ unsigned lower(const U* a,unsigned n,U v){
    unsigned i=0;
    while(i<n){unsigned m=i+(n-i)/2;if(a[m]<v)i=m+1;else n=m;}
    return i;
}
__global__ void join(const U* values,const Support* supports,unsigned n,U lo,U hi,unsigned* counts){
    unsigned i=blockIdx.x;
    U x=values[i];
    unsigned a=lower(values,n,lo>x?lo-x:0),b=lower(values,n,hi-x);
    Support f=supports[i];
    for(unsigned j=a+threadIdx.x;j<b;j+=blockDim.x){
        Support g=supports[j];
        if((f.mask&g.mask)||(f.p&&(f.p==g.p||f.p==g.q))||(f.q&&(f.q==g.p||f.q==g.q)))continue;
        atomicAdd(counts+(x+values[j]-lo),1);
    }
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    U first=std::stoull(argv[1]),end=std::stoull(argv[2]),step=10000000;
    if(end<=first||end>1000000000001ULL)return 2;
    U limit=end-1;unsigned cap=1;while(U(cap)*cap<=limit)++cap;
    std::vector<bool> sieve(cap+1,true);
    for(unsigned p=2;p<=cap;++p)if(sieve[p]){primes.push_back(p);for(U j=U(p)*p;j<=cap;j+=p)sieve[j]=false;}
    if(limit>=1)products(1,{0,0,0},0,limit);
    std::sort(terms.begin(),terms.end(),[](auto a,auto b){return a.value<b.value;});
    std::vector<U> values;std::vector<Support> support;
    for(auto row:terms){if(!values.empty()&&row.value<=values.back())return 3;values.push_back(row.value);support.push_back(row.support);}
    U* gx;Support* gf;unsigned* gh;
    ok(cudaMalloc(&gx,values.size()*sizeof(U)));ok(cudaMalloc(&gf,support.size()*sizeof(Support)));ok(cudaMalloc(&gh,step*sizeof(unsigned)));
    ok(cudaMemcpy(gx,values.data(),values.size()*sizeof(U),cudaMemcpyHostToDevice));ok(cudaMemcpy(gf,support.data(),support.size()*sizeof(Support),cudaMemcpyHostToDevice));
    std::vector<unsigned> h(step);
    for(U lo=first;lo<end;lo+=step){
        U hi=std::min(lo+step,end),size=hi-lo;
        ok(cudaMemset(gh,0,size*sizeof(unsigned)));
        unsigned rows=std::lower_bound(values.begin(),values.end(),hi)-values.begin();
        if(rows)join<<<rows,128>>>(gx,gf,values.size(),lo,hi,gh);
        ok(cudaGetLastError());ok(cudaMemcpy(h.data(),gh,size*sizeof(unsigned),cudaMemcpyDeviceToHost));
        std::vector<U> bins;unsigned pk=0;U at=lo,hash=0;
        for(U j=0;j<size;++j){unsigned v=h[j];if(v>=bins.size())bins.resize(v+1);++bins[v];if(v>pk){pk=v;at=lo+j;}hash=hash*1000000007ULL+v;}
        std::cout<<lo<<" "<<hi<<" "<<pk<<" "<<at<<" "<<hash;
        for(size_t k=0;k<bins.size();++k)if(bins[k])std::cout<<" "<<k<<":"<<bins[k];
        std::cout<<std::endl;
    }
}
