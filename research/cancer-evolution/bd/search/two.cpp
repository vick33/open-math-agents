#define ORDER 12
#define main unused_main
#include "sizes.hpp"
#undef main
int main(){
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)id[i][j]=id[j][i]=i*(i-1)/2+j;
    int total=0,connected=0,hits=0,a,m;
    while(scanf(" G %d",&a)==1){
        int rows[n];
        for(int i=0;i<n;i++)if(scanf("%d",rows+i)!=1)return 2;
        if(scanf("%d",&m)!=1)return 3;
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)
            if((i<a)==(j<a))A[i][j]=(rows[i]>>(i<a?j:j-a))&1;
        for(int h=0;h<m;h++){
            for(int i=0;i<a;i++){
                int z;if(scanf("%d",&z)!=1)return 4;
                for(int j=a;j<n;j++)A[i][j]=A[j][i]=(z>>(j-a))&1;
            }
            total++;
            int seen=1;
            for(int z=0;z<n;z++)for(int i=0;i<n;i++)if(seen>>i&1)
                for(int j=0;j<n;j++)if(A[i][j])seen|=1<<j;
            if(seen!=4095)continue;
            connected++;
            for(int i=0;i<n;i++){
                int d=0;for(int j=0;j<n;j++)d+=A[i][j];
                if(d<1||d>10)return 5;
                u[i]=2520/d;
            }
            for(int i=0;i<n;i++){
                t[i]=0;for(int j=0;j<n;j++)t[i]+=u[j]*A[i][j];
            }
            if(exclude<1000003>()||exclude<1000000007>())continue;
            hits++;
            int v=0,b=0;
            putchar(63+n);
            for(int i=0;i<n;i++)for(int j=0;j<i;j++){
                v=2*v+A[i][j];
                if(++b==6){putchar(63+v);b=0;v=0;}
            }
            putchar(10);
        }
    }
    fprintf(stderr,"tested %d connected %d retained %d\n",total,connected,hits);
}
