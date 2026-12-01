#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using U=std::uint64_t;
std::string decimal(unsigned __int128 v){
    if(!v)return "0";
    std::string s;while(v){s.push_back('0'+v%10);v/=10;}
    std::reverse(s.begin(),s.end());return s;
}
int main(int argc,char** argv){
    if(argc!=3)return 1;
    const unsigned k=std::stoul(argv[1]);const U h=std::stoul(argv[2]);
    if(k<1||k>9)return 2;
    U m=1;for(unsigned i=0;i<k;++i)m*=10;
    if(h>=m)return 3;
    std::vector<unsigned char> occurs(m);
    U z=U(1)<<k,period=0;
    while(!occurs[z]){occurs[z]=1;++period;z=(z*2)%m;}
    if(z!=(U(1)<<k))return 4;
    U count=0;
    for(U n=0;n<=h;++n)count+=occurs[(m-n)%m];
    unsigned __int128 lowers=0,uppers=0,weight=0;
    constexpr U scale=1000000000;
    for(U x=0;x<m;++x){
        if(x%10 && count){
            std::string digits=std::to_string(x);
            std::reverse(digits.begin(),digits.end());
            digits.append(k-digits.size(),'0');
            U q=std::stoull(digits);
            lowers+=static_cast<unsigned __int128>(count)*(m*scale/(q+1));
            uppers+=static_cast<unsigned __int128>(count)*((m*scale-1)/q+1);
            weight+=count;
        }
        count-=occurs[(x+m-h)%m];count+=occurs[(x+1)%m];
    }
    std::cout<<k<<" "<<h<<" "<<decimal(lowers)<<" "<<decimal(uppers)<<" "<<period*scale<<" "<<decimal(weight)<<"\n";
}
