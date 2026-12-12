#define ORDER 12
#define main unused_main
#include "sizes.hpp"
#undef main
#include <random>
#include <vector>
int main(){
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)id[i][j]=id[j][i]=i*(i-1)/2+j;
    std::mt19937 rng(3418);
    int order[n];
    for(int i=0;i<n;i++)order[i]=i;
    for(int rep=0;rep<100;rep++){
        std::shuffle(order,order+n,rng);
        for(int del=-1;del<1;del++){
            for(int i=0;i<n;i++)for(int j=0;j<n;j++){
                int a=order[i],b=order[j];
                bool edge=a!=b && (a/3==b/3 ||
                    (a%3==0 && b%3==0 && a/6==b/6) ||
                    (a%3!=0 && b%3!=0 && a/6!=b/6));
                if(del==0 && std::min(a,b)==0 && std::max(a,b)==3)edge=false;
                A[i][j]=edge;
            }
            for(int i=0;i<n;i++){
                int deg=0;for(int j=0;j<n;j++)deg+=A[i][j];
                u[i]=2520/deg;
            }
            for(int i=0;i<n;i++){
                t[i]=0;for(int j=0;j<n;j++)t[i]+=u[j]*A[i][j];
            }
            bool x=exclude<1000003>(), y=exclude<1000000007>();
            if(x!=(del==0) || y!=(del==0))return 1;
        }
    }
    puts("12-vertex tangent graph retained and single-edge deletion excluded in both fields under 100 random permutations.");
}
