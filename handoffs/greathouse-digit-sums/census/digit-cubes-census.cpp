#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
#include "gaston-cubes-digits.cpp"
#ifdef ODD_SIEVE
#include "gaston-prime-interval-retry.cpp"
#else
#include "gaston-segment-sieve.cpp"
#endif
using U=uint64_t;
struct Counts { U primes=0, cube=0, sum=0, both=0; };
Counts operator+(Counts a, Counts b){return {a.primes+b.primes,a.cube+b.cube,a.sum+b.sum,a.both+b.both};}
pair<int,int> reference_digits(U n){
    int a=0,b=0;
    for(char c:to_string(n)){int d=c-'0';a+=d;b+=d*d*d;}
    return {a,b};
}
int main(int argc,char**argv){
    U maxn=argc>1?stoull(argv[1]):10000000000ULL;
    if(maxn>100000000000ULL)return 1;
    unsigned t=sqrtl(maxn)+2;
    t=max(t,15000U);
    vector<bool> prime(t+1,true);
    vector<uint32_t> base;
    prime[0]=prime[1]=false;
    for(unsigned i=2;i<=t;++i)if(prime[i]){
        base.push_back(i);for(U j=U(i)*i;j<=t;j+=i)prime[j]=false;
    }
    vector<unsigned> oddBase(base.begin()+1,base.end());
    mt19937_64 rng(20261201);
    for(U i=0;i<100000;++i){U n=i<20000?i:rng();if(digit_sums(n)!=reference_digits(n))throw runtime_error("digit lookup");}
    vector<U> ends{10,100,1000,10000,38653};
    for(U e=100000;e<=maxn;e*=10)ends.push_back(e);
    ends.erase(remove_if(ends.begin(),ends.end(),[&](U x){return x>maxn;}),ends.end());
    if(ends.empty()||ends.back()!=maxn)ends.push_back(maxn);
    U begin=0;
    Counts total;
    cout<<"limit primes prime_cubes prime_sum joint\n";
    for(U end:ends){
        constexpr U block=524288; size_t nb=(end-begin)/block+1;
        vector<Counts> shards(nb);
        #pragma omp parallel for schedule(dynamic)
        for(size_t i=0;i<nb;++i){
            U lo=begin+i*block,hi=min(lo+block,end+1);
            auto count=[&](U n){int s=0,c=0;
#ifdef ODD_SIEVE
                U t=n;while(t){int d=t%10;t/=10;s+=d;c+=d*d*d;}
#else
                tie(s,c)=digit_sums(n);
#endif
                auto &r=shards[i];
                ++r.primes; r.cube+=prime[c];r.sum+=prime[s];r.both+=prime[c]&&prime[s];};
#ifdef ODD_SIEVE
            auto ps=prime_interval(lo,hi-1,oddBase);
            for(auto n:ps){if(n<lo||n>=hi)abort();count(n);}
#else
            vector<uint8_t> v;sieve_segment(lo,hi,base,v);
            for(U j=0;j<v.size();++j)if(v[j])count(lo+j);
#endif
        }
        total=accumulate(shards.begin(),shards.end(),total);
        if(end<=38653){
            Counts test;
            for(U i=2;i<=end;i++){
                bool p=true;for(U f=2;f*f<=i;f++) if(i%f==0){p=false;break;}if(!p)continue;
                auto [s,c]=reference_digits(i);
                ++test.primes;test.cube+=prime[c];test.sum+=prime[s];test.both+=prime[c]&&prime[s];
            }
            if(tie(test.primes,test.sum,test.cube,test.both)!=tie(total.primes,total.sum,total.cube,total.both))throw runtime_error("small control");
        }
        if(end==38653 && (total.cube!=1000||total.both!=893))throw runtime_error("OEIS first 1000 control");
        cout<<end<<" "<<total.primes<<" "<<total.cube<<" "<<total.sum<<" "<<total.both<<endl; begin=end+1;
    }
}
