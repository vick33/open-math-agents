#define main restricted_main
#include "sizes.hpp"
#undef main
#include <cstdlib>
#include <cstring>
// The scaled coefficient test uses a rigorous upper rounding for every edge.
constexpr int64_t SCALE=1LL<<30;
int64_t table[n+1][n+1];
int degree[n],adj[n];
int main(){
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)id[i][j]=id[j][i]=i*(i-1)/2+j;
    for(int i=1;i<=n;i++)for(int j=1;j<=n;j++)if(i+j>2){
        int den=2*i*j-i-j;
        table[i][j]=((i+j)*SCALE+den-1)/den;
    }
    int total=0,regular=0,survive=0,second=0,unknown=0;
    char line[64];
    while(fgets(line,sizeof(line),stdin)){
        constexpr int bytes=(K+5)/6;
        if(strlen(line)!=bytes+2 || line[0]!=63+n || line[bytes+1]!=10)return 2;
        uint64_t bits=0;
        for(int i=1;i<=bytes;i++)bits=(bits<<6)|(line[i]-63);
        bits<<=(64-6*bytes);
        for(auto &x:adj)x=0;
        for(int i=1;i<n;i++)for(int j=0;j<i;j++){
            unsigned b=bits>>63;
            adj[i]|=b<<j;adj[j]|=b<<i;bits<<=1;
        }
        total++;
        if(total%10000000==0)fprintf(stderr,"processed %d retained %d second %d unresolved %d\n",total,survive,second,unknown);
        int diff=0;
        for(int i=0;i<n;i++){
            int d=__builtin_popcount(adj[i]);
            if(d==0)return 3;
            degree[i]=d;u[i]=2520/d;
            diff|=degree[0]^d;
        }
        if(!diff){regular++;continue;}
        int64_t sum=0;
        for(int i=0;i<n;i++){
            int x=0;
            for(int z=adj[i];z;z&=z-1)x+=u[__builtin_ctz(z)];
            t[i]=x;
            sum-=SCALE*x*x;
            for(int z=adj[i]&((1<<i)-1);z;z&=z-1){
                int j=__builtin_ctz(z);
                int e=(x-u[j])*t[j]+(t[j]-u[i])*x;
                sum+=table[degree[i]][degree[j]]*e;
            }
        }
        if(sum<0)continue;
        survive++;
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i][j]=(adj[i]>>j)&1;
        if(exclude<1000003>())continue;
        second++;
        if(exclude<1000000007>())continue;
        unknown++;
        fputs(line,stdout);fflush(stdout);
    }
    fprintf(stderr,"tested %d regular %d retained %d second %d unresolved %d\n",total,regular,survive,second,unknown);
    return unknown!=0;
}
