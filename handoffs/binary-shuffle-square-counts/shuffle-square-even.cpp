// Independent forward calculation at odd half-length. Complementation swaps parity.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
#include <omp.h>
#include "selected-shuffle-half.cpp"
#include "gaston-even-index.cpp"
#include "beauty-ordered-suffix-retry.cpp"
using std::vector;
using U=unsigned;
using Wide=uint64_t;
U reverse_queue(U q){
    U r=1;
    while(q>1){r=2*r+(q&1);q>>=1;}
    return r;
}
void check_helpers(){
    std::mt19937_64 gen(20261202);
    for(U count=1;count<200;++count){
        vector<Wide> bits((count+63)/64);for(auto& x:bits)x=gen();
        for(U z=0;z<count;++z){
            Wide expected=(bits[z/64]>>(z%64))&1;
            for(U v=z+1;v<count;++v)expected+=2*((bits[v/64]>>(v%64))&1);
            if(expected!=ordered_suffix(bits,z,count))throw std::runtime_error("suffix");
        }
    }
    for(U trial=0;trial<100;++trial){
        U limit=1+gen()%100;
        vector<vector<U>> rows(100),expected(limit);
        for(U z=0;z<rows.size();++z)for(U q=1;q<limit;++q)if(gen()%5==0){
            rows[z].push_back(q);expected[q].push_back(z);
        }
        vector<Wide> offsets;vector<U> labels;even_index(rows,limit,offsets,labels);
        for(U q=0;q<limit;++q)if(vector<U>(labels.begin()+offsets[q],labels.begin()+offsets[q+1])!=expected[q])
            throw std::runtime_error("CSR");
    }
}
int main(int argc,char** argv){
    if(argc!=4)return 2;
    U n=std::stoul(argv[1]);if(n<1||n>25||!(n&1))return 2;
    const U count=1u<<(n-1),limit=4*count,words=(count+63)/64;
    const U first=std::stoul(argv[2]),last=std::stoul(argv[3]);
    if(first>=last||last>count)return 2;
    check_helpers();
    vector<vector<U>> rows={{1}};
    for(U t=1;t<n;++t){
        vector<vector<U>> next(2*rows.size());
        #pragma omp parallel for schedule(dynamic,64)
        for(size_t z=0;z<rows.size();++z)for(int b=0;b<=1;++b)half_step(rows[z],b,next[2*z+b]);
        rows.swap(next);
    }
    #pragma omp parallel for schedule(dynamic,64)
    for(U z=0;z<count;++z){
        vector<U> dest;
        half_step(rows[z],__builtin_parity(z),dest);
        rows[z].swap(dest);
    }
    vector<Wide> offsets;vector<U> labels;
    even_index(rows,limit,offsets,labels);
    std::cerr<<"even word/queue memberships "<<labels.size()<<std::endl;
    // Store reversed-column IDs directly in each row; CSR labels still refer to unreversed columns.
    #pragma omp parallel for schedule(dynamic,64)
    for(U z=0;z<count;++z)for(U& q:rows[z])q=reverse_queue(q);
    vector<vector<Wide>> dense(limit);
    #pragma omp parallel for schedule(dynamic,256)
    for(U q=1;q<limit;++q)if(offsets[q+1]-offsets[q]>std::max<U>(4,words/3)){
        dense[q].assign(words,0);
        for(Wide k=offsets[q];k<offsets[q+1];++k){U z=labels[k];dense[q][z/64]|=Wide(1)<<(z%64);}
    }
    Wide total=0;
    for(U start=first;start<last;start+=65536){
        U stop=std::min(start+65536,last);
        #pragma omp parallel reduction(+:total)
        {
            vector<Wide> hit(words);
            #pragma omp for schedule(dynamic,16)
            for(U z=start;z<stop;++z){
                std::fill(hit.begin()+z/64,hit.end(),0);
                for(U q:rows[z]){
                    if(!dense[q].empty()){
                        const Wide* b=dense[q].data();
                        for(U w=z/64;w<words;++w)hit[w]|=b[w];
                    }else{
                        auto end=labels.begin()+offsets[q+1];
                        auto it=std::lower_bound(labels.begin()+offsets[q],end,z);
                        for(;it!=end;++it)hit[*it/64]|=Wide(1)<<(*it%64);
                    }
                }
                total+=ordered_suffix(hit,z,count);
            }
        }
        std::cerr<<"finished "<<stop<<" partial "<<total<<std::endl;
    }
    std::cout<<"n "<<n<<" range "<<first<<" "<<last<<" square_words "<<2*total
             <<" half_queue_memberships "<<2*Wide(labels.size())<<std::endl;
}
