#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
#include "gaston-ordered-below.cpp"
#include "beauty-mobius.cpp"
using U=uint64_t;
struct Term {U value; unsigned square,cube;};
void append_factors(unsigned x,const std::vector<unsigned>& spf,std::vector<unsigned>& out){
    while(x>1){unsigned p=spf[x];out.push_back(p);while(x%p==0)x/=p;}
}
int main(int argc,char**argv){
    U lim=argc>1?std::stoull(argv[1]):1000000000000ULL;
    if(lim>1000000000000ULL||lim<1000)return 2;
    unsigned top=1;while(U(top+1)*(top+1)<=lim)++top;
    std::vector<unsigned> spf(top+1);
    for(unsigned p=2;p<=top;p++)if(!spf[p])for(unsigned j=p;j<=top;j+=p)if(!spf[j])spf[j]=p;
    const auto mu=mobius_values(top);
    for(unsigned n=1;n<=top;n++){unsigned x=n;int val=1;while(x>1){auto p=spf[x];x/=p;if(x%p==0){val=0;break;}val=-val;}if(mu[n]!=val)return 3;}
    if(mobius_values(0)!=std::vector<int>{0})return 4;
    for(unsigned m=0;m<35;m++)for(unsigned bound=0;bound<80;bound++){
        std::vector<U> v;for(unsigned i=1;i<=m;i++)if(i%5!=0)v.push_back(i);
        U control=0;for(auto a:v)for(auto b:v)control+=a+b<=bound;
        if(ordered_below(v,bound)!=control)return 5;
    }
    std::vector<Term> terms;
    for(unsigned b=1;U(b)*b*b<=lim;b++)if(mu[b]){
        U cube=U(b)*b*b;
        for(unsigned x=1;U(x)*x<=lim/cube;x++)terms.push_back({U(x)*x*cube,x,b});
    }
    std::sort(terms.begin(),terms.end(),[](auto a,auto b){return a.value<b.value;});
    for(size_t i=1;i<terms.size();i++)if(terms[i-1].value==terms[i].value)return 6;
    std::vector<U> cuts;for(U n=1000;n<=lim;n*=10)cuts.push_back(n);
    const std::vector<U> moduli={1,2,4,8,9,12,16,25,27,32,36,49,64,72,81,100,121,125,144,225,400,900};
    for(U g:moduli){
        std::vector<std::vector<U>> sets(top+1);
        for(auto v:terms)if(v.value%g==0){
            U u=v.value/g;
            std::vector<unsigned> ps;append_factors(v.square,spf,ps);append_factors(v.cube,spf,ps);
            std::sort(ps.begin(),ps.end());ps.erase(std::unique(ps.begin(),ps.end()),ps.end());
            std::vector<unsigned> divs={1};
            for(auto p:ps)if(u%p==0){size_t n=divs.size();for(size_t i=0;i<n;i++)divs.push_back(divs[i]*p);}
            for(unsigned d:divs){if(d>top||!mu[d])return 7;sets[d].push_back(v.value);}
        }
        std::vector<int64_t> counts(cuts.size());
        for(unsigned d=1;d<=top;d++)if(!sets[d].empty())
            for(size_t i=0;i<cuts.size();i++)counts[i]+=mu[d]*int64_t(ordered_below(sets[d],cuts[i]));
        for(size_t i=0;i<cuts.size();i++){
            if(cuts[i]<=100000){int64_t test=0;for(auto a:terms){if(a.value>=cuts[i])break;for(auto b:terms){if(a.value+b.value>cuts[i])break;test+=std::gcd(a.value,b.value)==g;}}if(counts[i]!=test)return 8;}
            std::cout<<cuts[i]<<" "<<g<<" "<<counts[i]<<std::endl;
        }
    }
}