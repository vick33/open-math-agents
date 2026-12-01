// Count all roots of every binary ambient word, grouped by an ambient prefix.
// All counts are exact. Complement symmetry allows fixing the first bit to zero.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <vector>
#include <omp.h>
struct Root {
    uint32_t first[2], second[41][2];
    explicit Root(int n, unsigned bits) {
        const unsigned mask=(1u<<n)-1;
        first[1]=bits; first[0]=mask^bits;
        for(int t=0;t<2*n;t++){
            second[t][0]=second[t][1]=0;
            for(int i=0;i<=n;i++){
                int j=t-i;
                if(j>=0 && j<n)second[t][(bits>>j)&1u]|=1u<<i;
            }
        }
    }
    inline unsigned step(int t,unsigned s,int b) const {
        return ((s&first[b])<<1)|(s&second[t][b]);
    }
};
static void walk(const Root& root,int t,int end,unsigned state,unsigned word,uint16_t* counts){
    if(t==end){++counts[word]; return;}
    for(int b=0;b<=1;b++){
        unsigned next=root.step(t,state,b);
        if(next)walk(root,t+1,end,next,(word<<1)|b,counts);
    }
}
int main(int argc,char** argv){
    if(argc<2 || argc>4)return 2;
    int n=std::atoi(argv[1]); if(n<1||n>20)return 2;
    int prefix=std::min(2*n,n>15?12:10), shards=1<<(prefix-1);
    int start=argc>2?std::atoi(argv[2]):0;
    int stop=argc>3?std::atoi(argv[3]):shards;
    if(start<0 || stop>shards || start>=stop)return 2;
    std::vector<Root> roots;
    for(unsigned u=0;u<(1u<<n);u+=2)roots.emplace_back(n,u);
    unsigned best=0;unsigned long long bestWord=0;unsigned long long tied=0,positive=0,total=0;
    #pragma omp parallel
    {
        std::vector<uint16_t> counts(1u<<(2*n-prefix));
        #pragma omp for schedule(dynamic)
        for(int head=start;head<stop;head++){
            std::fill(counts.begin(),counts.end(),0);
            for(const auto& root:roots){
                unsigned state=1;
                for(int t=0;t<prefix && state;t++)state=root.step(t,state,(head>>(prefix-1-t))&1);
                if(state)walk(root,prefix,2*n,state,0,counts.data());
            }
            unsigned top=0;unsigned long long where=0;unsigned long long ties=0,support=0,sum=0;
            for(unsigned suffix=0;suffix<counts.size();suffix++){
                unsigned c=counts[suffix];sum+=c;support+=c!=0;
                if(c>top){top=c;where=(static_cast<unsigned long long>(head)<<(2*n-prefix))|suffix;ties=1;}
                else if(c==top)++ties;
            }
            #pragma omp critical
            {
                if(top>best){best=top;bestWord=where;tied=ties;}
                else if(top==best){tied+=ties;bestWord=std::min(bestWord,where);}
                positive+=support;total+=sum;
            }
        }
    }
    std::printf("n %d prefix_bits %d shards [%d,%d) of %d best %u first_word %llu ties_zero %llu positive_zero %llu incidences_zero %llu\n",
       n,prefix,start,stop,shards,best,bestWord,tied,positive,total);
}
