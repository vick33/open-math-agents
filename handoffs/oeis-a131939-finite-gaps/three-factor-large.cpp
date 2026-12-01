#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <map>
#include <stdexcept>
#ifdef PRODUCT_FORM
#include "gaston-three-factor-powers.cpp"
#else
#include "beauty-three-factor-remove.cpp"
#endif
using N=uint64_t;
std::vector<unsigned> small_primes(){
    std::vector<bool> composite(1000010);
    std::vector<unsigned> p;
    for(unsigned n=2;n<composite.size();n++) if(!composite[n]){
        p.push_back(n);
        if(N(n)*n<composite.size()) for(unsigned j=n*n;j<composite.size();j+=n) composite[j]=true;
    }
    return p;
}
bool oracle(N x,const std::vector<unsigned>& primes){
    unsigned count=0;
    for(N p:primes){
        if(p*p>x) break;
        while(x%p==0){++count;x/=p;}
    }
    return count+unsigned(x>1)==3;
}
void check(const std::vector<unsigned>& primes){
    N rng=734161971;
    for(int i=0;i<430;i++){
        rng=(rng*1664525+1013904223)&0xffffffff;
        N l=i==0?1:1+(rng*211) % 999999997000ULL;
        if(i>400) l=1+(i-400)*(i-400);
        N h=l+(i==0?100000:i%150);
        std::vector<N> expected;
        for(N x=l;x<=h;x++) if(oracle(x,primes)) expected.push_back(x);
        if(triples(l,h,primes)!=expected) throw std::runtime_error("oracle disagreement");
    }
}
struct Entry{N count=0,first=0,index=0;};
struct Segment{N count=0,first=0,last=0;std::map<N,Entry> hist;};
void add(Segment& s,N lower,N upper,N index,N count=1){
    auto &v=s.hist[upper-lower];
    if(!v.count){v.first=lower;v.index=index;}
    v.count+=count;
}
int main(int argc,char** argv){
    if(argc!=2) return 2;
    auto primes=small_primes();
    if(std::string(argv[1])=="check"){
        check(primes);
        std::cout<<"passed 430 independent trial-division intervals"<<std::endl;
        return 0;
    }
    N limit=std::stoull(argv[1]);
    if(limit<10||limit>1000000000000ULL) return 2;
    N prevcut=0;
    Segment total;
    for(N power=10;;power*=10){
        N cut=std::min(power,limit);
        constexpr N chunk=160000;
        int n=(cut-prevcut+chunk-1)/chunk;
        constexpr int perBatch=2048;
        for(int batchStart=0;batchStart<n;batchStart+=perBatch){
        int batchSize=std::min(perBatch,n-batchStart);
        std::vector<Segment> blocks(batchSize);
        #pragma omp parallel for schedule(dynamic,1)
        for(int i=0;i<batchSize;i++){
            N l=prevcut+1+(batchStart+i)*chunk,h=std::min(cut,l+chunk-1);
            auto vec=triples(l,h,primes);
            auto &s=blocks[i];s.count=vec.size();
            if(s.count){s.first=vec.front();s.last=vec.back();}
            for(size_t j=1;j<vec.size();j++) add(s,vec[j-1],vec[j],j);
        }
        for(const auto& s:blocks){
            if(!s.count) continue;
            if(total.count) add(total,total.last,s.first,total.count);
            for(const auto &[g,e]:s.hist) add(total,e.first,e.first+g,total.count+e.index,e.count);
            if(!total.count) total.first=s.first;
            total.count+=s.count;total.last=s.last;
        }
        }
        N gaps=0;
        for(auto &[g,v]:total.hist) gaps+=v.count;
        if(gaps+1!=total.count) throw std::runtime_error("broken segment boundaries");
        std::cout<<"cut "<<cut<<" count "<<total.count<<" first "<<total.first<<" last "<<total.last<<"\n";
        for(auto &[g,e]:total.hist) std::cout<<g<<" "<<e.count<<" "<<e.first<<" "<<e.index<<"\n";
        std::cout.flush();
        if(cut==limit) break;
        prevcut=cut;
    }
}
