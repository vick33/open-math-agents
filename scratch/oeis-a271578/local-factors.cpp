#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
#include "gaston-mod-insert.cpp"
using Col=array<int,10>;
using Basis=array<Col,10>;
array<Col,16> columns;
array<array<int64_t,17>,2> coeff;
vector<int> inv;
int p;
void search(int i,int kept,int rank,const Basis& base){
    if(i==16){
        int degree=kept-rank;
        int sign=kept%2?-1:1;
        coeff[0][degree]+=sign;
        Basis aug=base;Col ones;ones.fill(1);
        if(!insert_vector(aug,ones,p,inv))coeff[1][degree]+=sign;
        return;
    }
    search(i+1,kept,rank,base);
    Basis next=base;
    bool independent=insert_vector(next,columns[i],p,inv);
    search(i+1,kept+1,rank+independent,next);
}
int separate_rank(vector<Col> vectors){
    int pivots=0;
    for(int col=0;col<10;++col){
        int j=pivots;while(j<int(vectors.size())&&!vectors[j][col])++j;
        if(j==int(vectors.size()))continue;
        swap(vectors[j],vectors[pivots]);int inverse=inv[vectors[pivots][col]];
        for(int i=pivots+1;i<int(vectors.size());++i){
            int factor=vectors[i][col]*inverse%p;
            for(int k=col;k<10;++k)vectors[i][k]=(vectors[i][k]-factor*vectors[pivots][k]+p*p)%p;
        }
        pivots++;
    }
    return pivots;
}
int main(int argc,char** argv){
    int group=stoi(argv[1]);int total=stoi(argv[2]);int count=0;mt19937 rng(271578);
    for(int i=0;i<16;++i){int r=i/4,c=i%4;columns[i][r]=1;columns[i][4+c]=1;columns[i][8]=(r==c);columns[i][9]=(r+c==3);}
    for(p=3;p<=1031;p+=2){
        bool prime=true;for(int d=3;d*d<=p;d+=2)if(p%d==0)prime=false;
        if(!prime||(p>1024&&p!=1031))continue;
        if(count++%total!=group)continue;
        inv.assign(p,0);inv[1]=1;for(int a=2;a<p;++a)inv[a]=p-(p/a)*inv[p%a]%p;
        for(int i=1;i<p;++i)if(i*inv[i]%p!=1)return 2;
        for(int t=0;t<45;t++){
            vector<Col> vs;Basis b{};int rank=0;
            uint32_t mask=rng();Col z;z.fill(1);
            for(int a=0;a<17;a++)if((mask>>a)&1){
                auto v=a==16?z:columns[a];vs.push_back(v);Basis before=b;
                bool fresh=insert_vector(b,v,p,inv);rank+=fresh;if(!fresh&&before!=b)return 3;
                if(rank!=separate_rank(vs))return 4;
            }
        }
        coeff={};Basis empty{};search(0,0,0,empty);
        cout<<p;
        for(int s=0;s<2;s++)for(int k=0;k<=7;k++)cout<<" "<<coeff[s][k];
        for(int s=0;s<2;s++)for(int k=8;k<17;k++)if(coeff[s][k])return 5;
        cout<<"\n";
    }
}
