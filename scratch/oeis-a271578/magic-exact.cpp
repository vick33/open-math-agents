#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
struct Row {array<int,4> x;uint64_t used;};
int main(int argc,char** argv){
    int S=argc>1?stoi(argv[1]):152;
    if(S<4||S>240||S%2) return 2;
    vector<int> prime;array<int,241> id;id.fill(-1);
    for(int x=3;x<S;x+=2){bool ok=true; for(int p:prime){if(p*p>x) break;if(x%p==0){ok=false;break;}}
        if(ok){id[x]=int(prime.size());prime.push_back(x);}
    }
    vector<Row> rows;
    for(int a:prime)for(int b:prime)if(a!=b)for(int c:prime)if(a!=c&&b!=c){
        int d=S-a-b-c;
        if(d>0&&id[d]>=0&&d!=a&&d!=b&&d!=c)
            rows.push_back({{a,b,c,d},(1ULL<<id[a])|(1ULL<<id[b])|(1ULL<<id[c])|(1ULL<<id[d])});
    }
    uint64_t pairs=0,even_pairs=0,choices=0,solutions=0;
    for(const auto& t:rows)for(const auto& b:rows){
        if(t.used&b.used)continue;
        pairs++;
        auto [a,c1,c2,d]=t.x;auto [e,f,g,h]=b.x;
        int offset_j=a+e-d-g,offset_k=d+h-a-f;
        if((S-offset_j-offset_k)%4) continue;
        even_pairs++;
        int half=(S-offset_j-offset_k)/2;
        array<int,4> rem{S-a-e,S-c1-f,S-c2-g,S-d-h};
        for(int i:prime){
            if(i>=rem[0])break;
            choices++;
            array<int,4> third{i,i+offset_j,half-i+offset_k,half-i};
            uint64_t used=t.used|b.used;
            bool valid=true;
            for(int col=0;col<4;col++){
                int x=third[col],y=rem[col]-x;
                if(x<=0||x>=S||y<=0||y>=S||id[x]<0||id[y]<0||x==y){valid=false;break;}
                uint64_t both=(1ULL<<id[x])|(1ULL<<id[y]);
                if(both&used){valid=false;break;}
                used|=both;
            }
            if(valid)solutions++;
        }
    }
    cout<<"{\"S\":"<<S<<",\"ordered_top_rows\":"<<rows.size()<<",\"disjoint_top_pairs\":"<<pairs<<",\"parity_eligible_pairs\":"<<even_pairs<<",\"third_row_first_prime_choices\":"<<choices<<",\"ordered_solutions\":"<<solutions<<"}\n";
}
