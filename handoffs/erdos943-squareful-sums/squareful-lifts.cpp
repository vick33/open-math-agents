#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include "gaston-squareful-singletons-retry.cpp"
using U=uint64_t;
struct Term {U value; uint32_t a,b;};
int main(int argc,char**argv){
    if(argc!=2)return 2;
    U n=std::stoull(argv[1]);if(n>1000000000000000ULL || !n)return 3;
    unsigned top=1;while(U(top+1)*(top+1)*(top+1)<=n)++top;
    std::vector<bool> sq(top+1,true);
    for(unsigned i=2;i*i<=top;i++)for(unsigned j=i*i;j<=top;j+=i*i)sq[j]=false;
    std::vector<Term> rows={{0,0,1}};
    for(U b=1;b<=top;b++)if(sq[b]){
        U cube=b*b*b,cap=n/cube;
        for(U a=1;a*a<=cap;a++)rows.push_back({a*a*cube,(uint32_t)a,(uint32_t)b});
    }
    std::sort(rows.begin(),rows.end(),[](auto a,auto b){return a.value<b.value;});
    for(size_t i=1;i<rows.size();i++)if(rows[i-1].value==rows[i].value)return 4;
    size_t j=rows.size();
    for(auto x:rows){
        while(j && rows[j-1].value>n-x.value)--j;
        if(!j || rows[j-1].value!=n-x.value)continue;
        auto y=rows[j-1];U g=std::gcd(x.value,y.value);
        U s=0,t=0,V=0,W=0;
        if(x.value&&y.value){auto left=split_singletons(x.value/g),right=split_singletons(y.value/g);
            s=left.first;V=left.second;t=right.first;W=right.second;
            if(g%s||g%t||std::gcd(s,t)!=1||std::gcd(s,V)!=1||std::gcd(t,W)!=1||s*V*g!=x.value||t*W*g!=y.value)return 5;}
        std::cout<<x.a<<" "<<x.b<<" "<<y.a<<" "<<y.b<<" "<<g<<" "<<s<<" "<<V<<" "<<t<<" "<<W<<"\n";
    }
}