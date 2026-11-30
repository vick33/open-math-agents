#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <cstdint>
#include <numeric>
using namespace std;
int pivot(int r,int m) {
    if(r<4)return r+1;
    if(r<8)return m-(r-4);
    if(r<14)return m/2+(r-10);
    if(r<20)return (m+1)/2+(r-16);
    if(r<23)return m/3+(r-21);
    return 2*m/3+(r-24);
}
bool extend(vector<int>& p,int r){
    int m=p.size(),n=m+1,a=pivot(r,m);
    if(a<1||a>m)return false;
    vector<int> out(n);
    for(int i=0;i<n;++i){
        int j=(i+a)%n;
        if(j==a)out[i]=a;
        else{
            int v=p[j-(j>a)];
            out[i]=v+(v>=a);
        }
        if(out[i]==i)return false;
    }
    p.swap(out);return true;
}
int main(int argc,char** argv){
    if(argc!=4)return 1;
    int shard=stoi(argv[1]),shards=stoi(argv[2]),L=stoi(argv[3]);
    vector<vector<int>> roots={{1,0,3,2},{1,3,0,2},{2,0,3,1},{2,3,1,0},{3,2,0,1},{3,2,1,0}};
    for(int i=4;i<10;++i){
        vector<vector<int>> next;
        for(auto& q:roots)for(int a=1;a<=i;++a){
            auto p=q;int n=i+1;vector<int> s(n);
            for(int j=0;j<i;++j)s[j+(j>=a)]=q[j]+(q[j]>=a);
            s[a]=a;rotate(s.begin(),s.begin()+a,s.end());
            bool ok=true;for(int j=0;j<n;++j)if(s[j]==j)ok=false;
            if(ok)next.push_back(s);
        }
        roots.swap(next);
    }
    int best=0;uint64_t total=1;for(int j=0;j<L;++j)total*=26;
    for(uint64_t w=shard;w<total;w+=shards){
        auto v=w;vector<int> rule(L);
        for(int j=0;j<L;++j){rule[j]=v%26;v/=26;}
        for(size_t t=0;t<roots.size();++t){
            auto p=roots[t];int ctr=0;
            while(p.size()<250&&extend(p,rule[ctr%L]))++ctr;
            if(int(p.size())>best){
                best=p.size();cout<<best<<" seed";for(int u:roots[t])cout<<" "<<u;
                cout<<" rule";for(int u:rule)cout<<" "<<u;cout<<"\n"<<flush;
            }
        }
    }
}
