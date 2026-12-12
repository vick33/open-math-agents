"""Cross-check the extension search using rooted conflicts instead of edge completions."""
from pathlib import Path
src=Path('extendpath.cpp').read_text(encoding="utf-8-sig")
i=src.index('bool join(')
j=src.index('long long tested',i)
src=src[:i]+'''// A connected component without a sink is an obstruction.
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
'''+src[j:]
Path('rootaudit.cpp').write_text(src)
