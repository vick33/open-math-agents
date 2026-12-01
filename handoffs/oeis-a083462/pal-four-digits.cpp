#include <array>
#include <cstdint>
int outer_offset(std::uint64_t head,std::uint64_t tail) {
    constexpr std::uint64_t modulus=10000000000000000ULL;
    static const auto reverse4=[] {
        std::array<unsigned,10000> a{};
        for(unsigned i=0;i<a.size();++i){
            unsigned value=i;
            for(int j=0;j<4;++j){a[i]=10*a[i]+value%10;value/=10;}
        }
        return a;
    }();
    std::uint64_t reversed=0;
    for(int j=0;j<4;++j){reversed=reversed*10000+reverse4[head%10000];head/=10000;}
    const auto offset=(reversed+modulus-tail)%modulus;
    return offset<=1000?static_cast<int>(offset):-1;
}
