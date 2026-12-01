// Each DAG node represents a finite language of words of fixed length, split by first bit.
// The two counts at a node add exactly. Equal-letter choices in a grid cell use set union.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <omp.h>
struct Node{int child[2];uint64_t count;};
struct Languages{
    std::vector<Node> nodes{{{0,0},0},{{0,0},1}};
    std::unordered_map<uint64_t,int> nodesByChildren,unions;
    static uint64_t key(unsigned a,unsigned b){return (uint64_t(a)<<32)|b;}
    int make(int left,int right){
        auto [it,add]=nodesByChildren.emplace(key(left,right),nodes.size());
        if(add)nodes.push_back({{left,right},nodes[left].count+nodes[right].count});
        return it->second;
    }
    int join(int a,int b){
        if(!a || a==b)return b;if(!b)return a;
        if(a>b)std::swap(a,b);
        assert(a!=1);
        auto k=key(a,b);
        auto it=unions.find(k);if(it!=unions.end())return it->second;
        Node x=nodes[a],y=nodes[b];int l=join(x.child[0],y.child[0]),r=join(x.child[1],y.child[1]);
        int v=make(l,r);unions.emplace(k,v);return v;
    }
    uint64_t count(int n,unsigned word){
        int grid[26][26]{};grid[n][n]=1;
        for(int i=n;i>=0;i--)for(int j=n;j>=i;j--){
            if(i==n&&j==n)continue;
            int edge[2]={0,0};
            if(i<n)edge[(word>>i)&1]=(i==j?grid[i][j+1]:grid[i+1][j]);
            if(j<n){int b=(word>>j)&1;edge[b]=join(edge[b],grid[i][j+1]);}
            grid[i][j]=make(edge[0],edge[1]);
        }
        return nodes.at(grid[0][0]).count;
    }
};
unsigned mirror(int n,unsigned u){
    unsigned v=0;for(int j=0;j<n;j++)v=(v<<1)|((u>>j)&1);
    return v&1?v^((1u<<n)-1):v;
}
int main(int argc,char** argv){
    if(argc!=2)return 2;
    int n=std::stoi(argv[1]);if(n<1||n>25)return 2;
    uint64_t maxcount=0,all=0,ties=0;unsigned least=0;
    #pragma omp parallel
    {
        uint64_t M=0,total=0,k=0;unsigned first=0;
        #pragma omp for schedule(dynamic,128)
        for(unsigned root=0;root<(1u<<n);root+=2){
            unsigned rev=mirror(n,root);if(rev<root)continue;
            unsigned mult=rev==root?1:2;
            auto c=Languages().count(n,root);
            total+=mult*c;if(c>M){M=c;k=mult;first=root;}else if(c==M){k+=mult;first=std::min(first,root);}
        }
        #pragma omp critical
        {all+=total;if(M>maxcount){maxcount=M;ties=k;least=first;}else if(maxcount==M){ties+=k;least=std::min(first,least);}}
    }
    std::cout<<"n "<<n<<" A331850 "<<maxcount<<" root_lsb_first "<<least<<" ties_first_zero "<<ties<<" incidences_first_zero "<<all<<std::endl;
}
