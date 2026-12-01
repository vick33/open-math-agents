#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include "pal-four-digits.cpp"
using u64=std::uint64_t;
using wide=unsigned __int128;
constexpr u64 mod=10000000000000000ULL, width=1000000000000000000ULL;
constexpr wide ceiling=wide(mod)*width, bottom=ceiling/10;
wide parse(const std::string& s){
    wide v=0;
    for(char c:s){if(c<'0'||c>'9')throw std::runtime_error("invalid decimal input");v=v*10+(c-'0');}
    return v;
}
// Independent reverse traversal tests both allowable last blocks against head.
int back_offset(u64 h,u64 tail) {
    u64 leading=tail/1000000000000ULL;
    u64 first=h%10000;
    u64 x=leading, reversed=0;
    for(int i=0;i<4;i++){reversed=reversed*10+x%10;x/=10;}
    if(first!=reversed && (tail%1000000000000ULL)<999999999000ULL)return -1;
    u64 target=0;
    for(int i=0;i<16;i++){target=10*target+h%10;h/=10;}
    u64 diff=(target+mod-tail)%mod;
    return diff<=1000?int(diff):-1;
}
int main(int argc,char** argv){
    if(argc==2 && std::string(argv[1])=="test"){
        std::uint64_t state=2295823;
        auto gen=[&](){state=state*6364136223846793005ULL+1442695040888963407ULL;return state;};
        for(int i=0;i<200000;++i){
            u64 h=mod/10+gen()%(mod-mod/10);
            u64 x=h,target=0;
            for(int j=0;j<16;++j){target=10*target+x%10;x/=10;}
            u64 d=i%2==0?gen()%1002:gen()%mod;
            u64 t=(target+mod-d)%mod;int want=d<=1000?int(d):-1;
            if(outer_offset(h,t)!=want||back_offset(h,t)!=want)return 2;
        }
        for(u64 h:{1000000000000000ULL,1100000000000000ULL,9999999999999999ULL}){
            u64 x=h,target=0;for(int j=0;j<16;++j){target=10*target+x%10;x/=10;}
            for(int d:{0,1,999,1000,1001}){
                u64 t=(target+mod-d)%mod;int want=d<=1000?d:-1;
                if(outer_offset(h,t)!=want||back_offset(h,t)!=want)return 3;
            }
        }
        std::cout<<"200015 function checks passed\n";return 0;
    }
    if(argc!=8)return 1;
    bool reverse=std::string(argv[1])=="back";
    u64 begin=std::stoull(argv[2]),end=std::stoull(argv[3]);
    wide l=parse(argv[4]),u=parse(argv[5]);u64 s=std::stoull(argv[6]),tail=std::stoull(argv[7]);
    if(begin<128||end<begin||tail>=mod||tail%65536!=0)return 5;
    u64 t=tail/65536,ambiguities=0,passed=0;
    constexpr u64 odd=mod/65536;
    for(u64 j=0;j<=end-begin;++j){
        if(l<bottom||l>=ceiling||u<l||u-l>=width||s<4)throw std::runtime_error("mantissa invariant");
        u64 h=u64(l/width),upper=u64(u/width);
        u64 e=reverse?end-j:begin+j;
        auto test=[&](u64 head){int off=reverse?back_offset(head,t*65536):outer_offset(head,tail);
            if(off>=0){++passed;std::cout<<"HIT "<<e<<" "<<off<<"\n";}};
        test(h);
        if(h!=upper){++ambiguities;test(upper==mod?mod/10:upper);}
        if(j==end-begin)break;
        if(reverse){
            t=(t+(t%2)*odd)/2;
            if(l<2*bottom){l*=5;u*=5;--s;}else{l/=2;u=(u+1)/2;}
        }else{
            tail+=tail;if(tail>=mod)tail-=mod;
            l*=2;u*=2;if(l>=ceiling){l/=10;u=(u+9)/10;++s;}
        }
    }
    std::cout<<"DONE "<<begin<<" "<<end<<" "<<(reverse?"back":"forward")<<" "<<ambiguities<<" "<<passed<<"\n";
}
