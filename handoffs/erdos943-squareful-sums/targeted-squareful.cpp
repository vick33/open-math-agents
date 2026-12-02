#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <omp.h>
#include "gaston-squarefuls.cpp"
#include "beauty-squareful-pairs-retry.cpp"
using U=uint64_t;
int main(int argc,char**argv){
    if(argc!=2)return 2;
    U limit=std::stoull(argv[1]);if(limit>1000000000000000ULL)return 3;
    auto xs=squarefuls(limit);xs.insert(xs.begin(),0);
    std::vector<U> targets;U n;while(std::cin>>n){if(n>limit||n<1)return 4;targets.push_back(n);}
    // This generator returns both orientations; the output order is irrelevant to cardinality here.
    std::vector<U> sample={0,1,4,8,9,16,25,27,32,36,49,64};
    for(U t=0;t<120;t++){
        auto got=ordered_squareful_pairs(sample,t);std::sort(got.begin(),got.end());
        std::vector<std::pair<U,U>> want;for(U a:sample)for(U b:sample)if(a+b==t)want.emplace_back(a,b);
        if(got!=want)return 5;
    }
    #pragma omp parallel for schedule(dynamic)
    for(size_t k=0;k<targets.size();k++){
        U t=targets[k];size_t j=std::upper_bound(xs.begin(),xs.end(),t)-xs.begin();U total=0;
        for(size_t i=0;i<j;i++){
            while(j && xs[j-1]>t-xs[i])--j;
            if(j<=i)break;
            if(xs[j-1]==t-xs[i])total+=1+(j-1!=i);
        }
        #pragma omp critical
        std::cout<<t<<" "<<total<<std::endl;
    }
}