#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
#include <omp.h>
#include "shuffle-count-25.cpp"
uint64_t naive(int n,unsigned u){
    std::set<unsigned> words;
    for(unsigned s=0;s<(1u<<(2*n));s++){
        if(__builtin_popcount(s)!=n)continue;
        int i=0,j=0;unsigned v=0;
        for(int k=0;k<2*n;k++)v|=((u>>((s>>k&1)?i++:j++))&1u)<<k;
        words.insert(v);
    }
    return words.size();
}
int main(int argc,char** argv){
    if(argc!=2)return 2;
    int n=std::atoi(argv[1]);if(n<1||n>25)return 2;
    uint64_t maxcount=0,all=0,ties=0;unsigned least=0;
    #pragma omp parallel
    {
        uint64_t M=0,total=0,k=0;unsigned first=0;
        #pragma omp for schedule(dynamic,64)
        for(unsigned root=0;root<(1u<<n);root+=2){
            auto c=count_self_shuffles(n,root);
            if(n<=8)assert(c==naive(n,root));
            total+=c;if(c>M){M=c;k=1;first=root;}else if(c==M){++k;first=std::min(first,root);}
        }
        #pragma omp critical
        {all+=total;if(M>maxcount){maxcount=M;ties=k;least=first;}else if(maxcount==M){ties+=k;least=std::min(first,least);}}
    }
    std::cout<<"n "<<n<<" A331850 "<<maxcount<<" root_lsb_first "<<least<<" ties_first_zero "<<ties<<" incidences_first_zero "<<all<<std::endl;
}
