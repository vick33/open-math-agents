#include <cstdio>
#include <cstdint>
#include <cassert>
#include <algorithm>
constexpr int n=ORDER,K=n*(n-1)/2;
int id[n][n],u[n],t[n],A[n][n];
template<int prime> bool exclude(){
    int M[K+1][K+1]={};
    for(int i=0;i<n;i++) {
        M[K][K]+=(n-1)*u[i];
        for(int j=0;j<i;j++){
            auto &r=M[id[i][j]];
            r[id[i][j]]=t[i]+t[j];
            r[K]=A[i][j];
            for(int z=0;z<n;z++){
                if(z!=j && A[i][z])r[id[z][j]]-=u[z];
                if(z!=i && A[j][z])r[id[i][z]]-=u[z];
            }
            M[K][id[i][j]]=(4*u[i]*u[j])%prime;
        }
    }
    for(auto &r:M) for(int &v:r)v=(v%prime+prime)%prime;
    for(int i=0;i<K;i++){
        int j=i;
        while(j<K && M[j][i]==0)j++;
        if(j==K)return false;
        if(j!=i)std::swap(M[i],M[j]);
        int64_t inv=1, base=M[i][i];
        for(int h=prime-2;h;h>>=1){
            if(h&1)inv=inv*base%prime;
            base=base*base%prime;
        }
        for(int k=i+1;k<=K;k++)M[i][k]=M[i][k]*inv%prime;
        for(int l=i+1;l<=K;l++){
            int64_t mult=prime-M[l][i];
            if(mult==prime)continue;
            for(int k=i+1;k<=K;k++)
                M[l][k]=(M[l][k]+mult*M[i][k])%prime;
        }
    }
    return M[K][K]!=0;
}
int main(){
    int count=0,connected=0,second=0,unresolved=0;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)id[i][j]=id[j][i]=i*(i-1)/2+j;
    unsigned long long m;
    while(scanf("%llu",&m)==1){
        count++;
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)A[i][j]=A[j][i]=(m>>id[i][j])&1;
        int seen=1;
        for(int it=0;it<n;it++)for(int i=0;i<n;i++)if(seen>>i&1)
            for(int j=0;j<n;j++)if(A[i][j])seen|=1<<j;
        if(seen!=(1<<n)-1)continue;
        connected++;
        for(int i=0;i<n;i++){
            int d=0;
            for(int j=0;j<n;j++)d+=A[i][j];
            u[i]=2520/d;
        }
        for(int i=0;i<n;i++){
            t[i]=0;for(int j=0;j<n;j++)if(A[i][j])t[i]+=u[j];
        }
        if(exclude<1000003>())continue;
        second++;
        if(exclude<1000000007>())continue;
        unresolved++;
        printf("%llu\n",m);
    }
    fprintf(stderr,"tested %d connected %d second %d unresolved %d\n",count,connected,second,unresolved);
    return unresolved!=0;
}
