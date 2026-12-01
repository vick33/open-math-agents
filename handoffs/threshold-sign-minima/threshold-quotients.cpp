#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U=uint64_t;
struct Counts {
    U x,r;std::vector<U> v,g;
    explicit Counts(U X):x(X),r(std::sqrt(static_cast<long double>(x))){
        while((r+1)*(r+1)<=x)++r;
        while(r*r>x)--r;
        for(U lo=1;lo<=x;){U a=x/lo;v.push_back(a);g.push_back(a-1);lo=x/a+1;}
        for(U p=2;p<=r;p++){
            U prior=pi(p-1);if(pi(p)==prior)continue;
            U square=p*p;
            for(size_t i=0;i<v.size() && v[i]>=square;i++)
                g[i]-=pi(v[i]/p)-prior;
        }
    }
    U pi(U t)const{
        if(t<2)return 0;
        size_t id=t<=r ? v.size()-t : x/t-1;
        assert(v[id]==t);return g[id];
    }
    // n is itself a floor quotient of x, so every n/k is one too.
    U largePrimes(U n,U p)const{
        U h=n/(p+1),res=0,base=pi(p);
        for(U k=1;k<=h;k++)res+=pi(n/k)-base;
        return res;
    }
};
int main(){
    for(U x=100000;x<=1000000000000ull;x*=10){
        Counts c(x);auto sq=c.r;
        U cube=std::cbrt(static_cast<long double>(x));
        while((cube+1)*(cube+1)*(cube+1)<=x)++cube;
        while(cube*cube*cube>x)--cube;
        std::vector<U> primes;for(U p=2;p<=sq;p++)if(c.pi(p)>c.pi(p-1))primes.push_back(p);
        int64_t score=int64_t(x)-2*int64_t(c.largePrimes(x,sq)),best=score;
        U smallest=primes.back(),largest=smallest,ties=1;
        for(size_t i=primes.size();i>0;i--){
            U p=primes[i-1];if(p<=cube)break;
            U N=x/p;
            int64_t jump=2*(int64_t(N-N/p)-2*int64_t(c.largePrimes(N,p)));
            score-=jump;
            U cutoff=i>=2?primes[i-2]:1;
            if(score<best){best=score;smallest=largest=cutoff;ties=1;}
            else if(score==best){smallest=std::min(smallest,cutoff);largest=std::max(largest,cutoff);ties++;}
        }
        std::cout<<"x "<<x<<" minimum "<<best<<" first_cut "<<smallest<<" last_cut "<<largest
                 <<" ties "<<ties<<" pi_x "<<c.pi(x)<<" cube_floor "<<cube<<std::endl;
    }
}
