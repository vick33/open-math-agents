// Extend a five-edge path to a candidate six-column system.
#include <cstdio>
#include <vector>
#include <algorithm>
#include <array>
#include <bit>
using namespace std;
struct Split{
    int a,b;
};
int M;
int size(int v){return __builtin_popcount(v);}
bool cross(int x,int y){return (x&y)&&(x&~y)&&(y&~x)&&(M&~(x|y));}
bool pairfit(Split x,Split y){return !(x.a&y.a && x.a&y.b && x.b&y.a && x.b&y.b);}
// A connected component without a sink is an obstruction.
// A sink cannot belong to a smaller obstruction. Recurse after removing it.
bool pass(const Split* a,int l){
    int pending=(1<<l)-1;
    while(pending) {
        int component=pending&-pending;
        int U=a[__builtin_ctz(component)].a;
        int old=0;
        while(old!=component){
            old=component;
            for(int i=0;i<l;i++)if(pending&(1<<i) && a[i].a&U){
                U|=a[i].a;
                component|=1<<i;
            }
        }
        int sink=0;
        for(int i=0;i<l;i++)if(component&(1<<i) && !(a[i].b&U)){
            sink=1<<i;
            break;
        }
        if(!sink)return false;
        pending^=sink;
    }
    return true;
}
bool feasible(initializer_list<Split> src){
    int best=99,root=1;
    for(int t=1;t<=M;t*=2){
        int cost=0;
        for(auto C:src)cost+=!((C.a|C.b)&t);
        if(cost<best){best=cost;root=t;if(!cost)break;}
    }
    for(int mask=0;mask<(1<<best);mask++){
        int g=0,i=0;
        Split a[8];
        for(auto C:src){
            if((C.a&root)||(!(C.b&root)&&((1<<g++)&mask)))swap(C.a,C.b);
            a[i++]=C;
        }
        if(pass(a,i))return true;
    }
    return false;
}
long long tested,approved,trial,after,ok,inputs;
void check(int n,int p,int q,int a,int b,int c,int rp,int rq,int z,int gz){
    int S0=M^63;
    Split P{p,rp|S0},Q{q,rq|S0},D{a,M^(a|z|gz)};
    Split X{S0,b|c},Y{b,S0|c},Z{c,S0|b};
    inputs++;
    if(feasible({Y,Z,D,P,Q}))__builtin_trap();
    if(!feasible({X,D,P,Q})||!feasible({Y,D,P,Q})||!feasible({Z,D,P,Q}))return;
    if(!feasible({X,Y,P,Q})&&!feasible({X,Z,P,Q})&&!feasible({Y,Z,P,Q}))return;
    for(int g1=0;g1<=M;g1++){
        if(size(g1)>3||size(S0&~(g1|gz))>3)continue;
        int O=M^g1;
        vector<Split> first;
        for(int x=O;x;x=(x-1)&O){
            if(x>(O^x)||min(size(x),size(O^x))<2)continue;
            Split R{x,O^x};
            tested++;
            if(!feasible({X,D,P,Q,R}))continue;
            if(!feasible({X,Y,D,P,Q,R})&&!feasible({X,Z,D,P,Q,R}))continue;
            if(!feasible({Y,Z,D,P,R})||!feasible({Y,Z,D,Q,R}))continue;
            first.push_back(R);
            approved++;
        }
        if(first.empty())continue;
        int must=S0&~(g1|gz);
        for(int rest=M^must;;rest=(rest-1)&(M^must)){
            int g2=rest|must;
            if(g2>=g1 && size(g2)<=3){
                int O2=M^g2;
                for(int y=O2;y;y=(y-1)&O2){
                    if(y>(O2^y)||min(size(y),size(O2^y))<2)continue;
                    Split S{y,O2^y};
                    if(!feasible({X,D,P,Q,S}))continue;
                    if(!feasible({X,Y,D,P,Q,S})&&!feasible({X,Z,D,P,Q,S}))continue;
                    for(auto R:first){
                        trial++;
                        if(!pairfit(R,S)||feasible({D,X,R,S}))continue;
                        after++;
                        if(!feasible({Y,Z,D,P,R,S})||!feasible({Y,Z,D,Q,R,S}))continue;
                        if(!feasible({D,P,Q,R,S}))continue;
                        if(!feasible({X,Y,P,Q,R,S})&&!feasible({X,Z,P,Q,R,S})&&!feasible({Y,Z,P,Q,R,S}))continue;
                        ok++;
                        if(ok<=2)printf("model %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",n,p,q,a,b,c,rp,rq,z,gz,R.a,R.b,S.a,S.b);
                    }
                }
            }
            if(!rest)break;
        }
    }
}
int main(){
    int p,q,a,b,c,rp,rq,z;
    while(scanf("%d%d%d%d%d%d%d%d",&p,&q,&a,&b,&c,&rp,&rq,&z)==8){
        for(int n=11;n<=12;n++){
            M=(1<<n)-1;
            for(int j=0;j<=2-size(z);j++)check(n,p,q,a,b,c,rp,rq,z,((1<<j)-1)<<6);
        }
    }
    printf("cases %lld tested %lld accepted %lld pairs %lld failed %lld models %lld\n",inputs,tested,approved,trial,after,ok);
}
