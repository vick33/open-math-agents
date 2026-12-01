#include <array>
#include <cstdint>
#include <iostream>
#include <string>
using u64=std::uint64_t;
using wide=unsigned __int128;
std::string str(wide x){if(x<10)return std::string(1,char('0'+x));return str(x/10)+char('0'+x%10);}
int main(int argc,char** argv){
    if(argc!=3)return 1;
    unsigned k=std::stoul(argv[1]);u64 H=std::stoull(argv[2]);
    if(k<1||k>9||H>1000000)return 1;
    u64 M=1;for(unsigned i=0;i<k;++i)M*=10;
    u64 m=u64(1)<<k,period=(M/m/5)*4,scale=1000000000;
    wide low=0,high=0,weight=0;
    for(u64 z=0;z<M;++z){
        if(z%10==0)continue;
        u64 residue=z%m;
        if(residue>H)continue;
        u64 terms=1+(H-residue)/m;
        // The rejected values are t=(z-residue)/m mod 5 among 0<=t<terms.
        u64 blocked=(z/m)%5;
        u64 count=terms -(blocked>=terms?0:(terms-1-blocked)/5+1);
        if(!count)continue;
        u64 q=0,x=z;
        for(unsigned j=0;j<k;++j){q=q*10+x%10;x/=10;}
        low+=wide(count)*(M*scale/(q+1));high+=wide(count)*((M*scale+q-1)/q);weight+=count;
    }
    std::cout<<k<<" "<<H<<" "<<str(low)<<" "<<str(high)<<" "<<period*scale<<" "<<str(weight)<<"\n";
}
