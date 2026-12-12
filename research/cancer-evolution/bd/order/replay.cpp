#include <cstdio>
#include <cstdint>
#include <algorithm>
#include <cstring>
using namespace std;
constexpr int n=11,K=55;
int id[n][n],u[n],t[n],A[n][n],d[n];
template<int p> bool reject(){
 int m[K+1][K+1]={};
 for(int i=0;i<n;i++){
  m[K][K]+=10*u[i];
  for(int j=0;j<i;j++){
   int h=id[i][j];
   m[K][h]=4*u[i]*u[j];
   m[h][h]=t[i]+t[j];
   m[h][K]=A[i][j];
   for(int z=0;z<n;z++){
    if(z!=j)m[h][id[z][j]]-=A[i][z]*u[z];
    if(z!=i)m[h][id[i][z]]-=A[j][z]*u[z];
   }
  }
 }
 for(auto &r:m)for(int &x:r)x=(x%p+p)%p;
 for(int k=0;k<K;k++){
  int i=k;
  while(i<K&&!m[i][k])i++;
  if(i==K)return false;
  if(i!=k)swap(m[i],m[k]);
  int64_t inv=1,b=m[k][k];
  for(int e=p-2;e;e>>=1){
   if(e&1)inv=inv*b%p;
   b=b*b%p;
  }
  for(int j=k+1;j<=K;j++)m[k][j]=inv*m[k][j]%p;
  for(i=k+1;i<=K;i++)if(m[i][k]){
   int64_t a=p-m[i][k];
   for(int j=k+1;j<=K;j++)m[i][j]=(m[i][j]+a*m[k][j])%p;
  }
 }
 return m[K][K]!=0;
}
int main(){
 int N=0,R=0,H=0,S=0,F=0;
 constexpr int64_t L=1LL<<30;
 int64_t table[11][11]={};
 for(int i=1;i<=10;i++)for(int j=1;j<=10;j++)if(i+j>2){
  int den=2*i*j-i-j;
  table[i][j]=((i+j)*L+den-1)/den;
 }
 char g[32];
 while(fgets(g,32,stdin)){
  if(strlen(g)!=12||g[0]!='J')return 2;
  N++;
  int h=0;
  fill(d,d+n,0);
  for(int i=0;i<n;i++)for(int j=0;j<i;j++){
   int x=((g[1+h/6]-63)>>(5-h%6))&1;
   id[i][j]=id[j][i]=h++;
   A[i][j]=A[j][i]=x;
   d[i]+=x;d[j]+=x;
  }
  if(*min_element(d,d+n)==*max_element(d,d+n)){R++;continue;}
  for(int i=0;i<n;i++)u[i]=2520/d[i];
  int64_t sum=0;
  for(int i=0;i<n;i++){
   int x=0;
   for(int j=0;j<n;j++)x+=A[i][j]*u[j];
   t[i]=x;
   sum-=L*x*x;
   for(int j=0;j<i;j++)if(A[i][j])
    sum+=table[d[i]][d[j]]*((x-u[j])*t[j]+(t[j]-u[i])*x);
  }
  if(sum<0)continue;
  H++;
  if(reject<1000003>())continue;
  S++;
  if(reject<1000000007>())continue;
  F++;
  fputs(g,stdout);
 }
 fprintf(stderr,"%d %d %d %d %d\n",N,R,H,S,F);
 return F!=0;
}
