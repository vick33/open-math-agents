#include <array>
#include <cstdint>
#include <iostream>
using namespace std;
int main(){
    for(int p: {3,5,7,11})for(int s:{0,1}){
        auto mod=[p](int n){int r=n%p;return r<0?r+p:r;};
        uint64_t count=0,limit=1;for(int i=0;i<7;i++)limit*=p-1;
        for(uint64_t u=0;u<limit;u++){
            uint64_t k=u;array<int,7> entries;
            for(int &x:entries){x=k%(p-1)+1;k/=p-1;}
            auto [a,b,c,e,f,g,i]=entries;int d=mod(s-a-b-c),h=mod(s-e-f-g);
            if(!d||!h)continue;
            int j=mod(i+a+e-d-g),v=mod(d+h-a-f);
            int l=mod((s-i-j-v)*(p+1)/2),z=mod(l+v);
            if(!j||!l||!z)continue;
            int m=mod(s-a-e-i),n=mod(s-b-f-j),o=mod(s-c-g-z),q=mod(s-d-h-l);
            if(!m||!n||!o||!q)continue;
            if(mod(m+n+o+q)!=s||mod(a+f+z+q)!=s||mod(d+g+j+m)!=s)return 2;
            count++;
        }
        cout<<p<<" "<<s<<" "<<count<<"\n";
    }
}
