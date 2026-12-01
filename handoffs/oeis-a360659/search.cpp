#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 const int N=argc>1?atoi(argv[1]):1000000, W=argc>2?atoi(argv[2]):5;
 vector<int> spf(N+1),primes;
 for(int k=2;k<=N;k++){if(!spf[k]){spf[k]=k;primes.push_back(k);}for(int p:primes){if(p>spf[k] || p>N/k)break;spf[k*p]=p;}}
 vector<int> mins(N+1),cut(N+1),S(N+1);vector<signed char> f(N+1,1);
 for(int k=2;k<=N;k++) f[k]=-f[k/spf[k]];
 for(int k=1;k<=N;k++){S[k]=S[k-1]+f[k];mins[k]=S[k];}
 auto flip=[&](int p){for(long long power=p;power<=N;power*=p)for(int m=power;m<=N;m+=power)f[m]=-f[m];};
 int stop=0;while(primes[stop]<=sqrt(N))stop++;
 for(int j=0;j<stop;j++){int p=primes[j];flip(p);for(int k=1;k<=N;k++){S[k]=S[k-1]+f[k];if(S[k]<mins[k]){mins[k]=S[k];cut[k]=j+1;}}}
 // Even if a near-minimal threshold was selected in the test, the stored best is global.
 int last=*max_element(cut.begin(),cut.end());
 for(int k=2;k<=N;k++)f[k]=-f[k/spf[k]];
 vector<vector<int>> by(last+1);for(int k=22;k<=N;k++)by[cut[k]].push_back(k);
 for(int j=0;j<=last;j++){
  if(j)flip(primes[j-1]);if(by[j].empty())continue;
  for(int k=1;k<=N;k++)S[k]=S[k-1]+f[k];
  for(int n:by[j]){
   int lo=max(0,j-W),hi=min((int)primes.size(),j+W);
   array<int,128> fields{};
   for(int t=lo;t<hi;t++){int p=primes[t],sg=t<j?1:-1;int term=sg,h=0;for(int u=n/p;u>0;u/=p){h+=term*S[u];term*=-sg;}fields[t-lo]=h;
    if(h>0){printf("SINGLE n=%d j=%d y=%d min=%d flip=%d val=%d\n",n,j,j?primes[j-1]:0,mins[n],p,mins[n]-2*h);return 0;}}
   for(int t=lo;t<hi;t++)for(int v=t+1;v<hi;v++){int p=primes[t],q=primes[v],a=t<j?1:-1,b=v<j?1:-1;int z=0,i=a;
    for(int u=n/p;u>=q;u/=p){int g=b;for(int w=u/q;w>0;w/=q){z+=i*g*S[w];g*=-b;}i*=-a;}
    int delta=-2*(fields[t-lo]+fields[v-lo])+4*z;if(delta<0){printf("PAIR n=%d j=%d y=%d min=%d flip=%d,%d val=%d\n",n,j,j?primes[j-1]:0,mins[n],p,q,mins[n]+delta);return 0;}
   }
  }
 }
 printf("No hit through %d, width %d, largest active prime %d\n",N,W,primes[last-1]);
}
