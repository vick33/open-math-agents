#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include "gaston-primitive-square-sieve.cpp"
#include "beauty-primitive-square-lattice-retry.cpp"
int main(){
    for(unsigned n: {0u,1u,2u,3u,4u,65u,100000000u}){
        auto a=primitive_square_multiplicative(n),b=primitive_square_lattice(n);
        if(a!=b||a.size()!=size_t(n)+1)return 1;
        std::array<uint64_t,4> moments{};unsigned maximum=0,at=0;
        for(unsigned j=0;j<=n;++j){
            uint64_t x=a[j],power=1;
            for(auto& sum:moments){power*=x;sum+=power;}
            if(x>maximum){maximum=x;at=j;}
        }
        std::cout<<n<<" maximum "<<maximum<<" first "<<at<<" moments";
        for(auto v:moments)std::cout<<" "<<v;
        std::cout<<std::endl;
    }
}
