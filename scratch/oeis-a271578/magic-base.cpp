#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
int main(int argc,char** argv){
    int low=argc>1?stoi(argv[1]):154,high=argc>2?stoi(argv[2]):350;
    mt19937 gen(271578);vector<bool> prime(high+1,true);prime[0]=prime[1]=false;
    for(int p=2;p*p<=high;p++) if(prime[p])for(int j=p*p;j<=high;j+=p)prime[j]=false;
    vector<int> ps;for(int p=3;p<=high;p+=2)if(prime[p])ps.push_back(p);
    for(int t=low;t<=high;t+=2){
        vector<array<int,4>> rows;
        for(auto a:ps) {if(4*a>=t)break;
            for(auto b:ps){if(b<=a)continue;if(a+3*b>=t)break;
                for(auto c:ps){if(c<=b)continue;int d=t-a-b-c;if(d<=c)break;
                    if(prime[d]){array<int,4>x{a,b,c,d};do{rows.push_back(x);}while(next_permutation(x.begin(),x.end()));}
                }
            }
        }
        if(rows.empty())continue;
        bool done=false;uniform_int_distribution<size_t> choose(0,rows.size()-1);
        for(int tries=0;tries<2000000&&!done;tries++){
            auto r=rows[choose(gen)],s=rows[choose(gen)];
            bool overlap=false;for(int a:r)for(int b:s)if(a==b)overlap=true;if(overlap)continue;
            array<int,4> col;for(int j=0;j<4;j++)col[j]=t-r[j]-s[j];
            int u=r[0]+s[0]-r[3]-s[2],v=r[3]+s[3]-r[0]-s[1];
            if((t-u-v)%4)continue;int half=(t-u-v)/2;
            for(int i:ps){if(i>=col[0]) break;
                array<int,4> row3{i,i+u,half-i+v,half-i};
                array<int,16> all;bool good=true;
                for(int j=0;j<4;j++){int x=row3[j],y=col[j]-x;
                    if(x<3||y<3||x>high||y>high||!prime[x]||!prime[y]){good=false;break;}
                    all[j]=r[j];all[4+j]=s[j];all[8+j]=x;all[12+j]=y;
                }
                if(!good)continue;
                auto tmp=all;sort(tmp.begin(),tmp.end());if(adjacent_find(tmp.begin(),tmp.end())!=tmp.end())continue;
                cout<<t;for(auto val:all)cout<<" "<<val;cout<<"\n";done=true;break;
            }
        }
    }
}
