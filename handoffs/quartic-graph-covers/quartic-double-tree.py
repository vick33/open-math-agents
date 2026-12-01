from pathlib import Path
import sys,json,time
d=Path(__file__).parent
def run(path):
    it=iter(map(int,path.read_text().split()));n,m,dim,num=(next(it) for _ in range(4))
    ed=[tuple(next(it) for _ in range(3)) for i in range(m)]
    rules=[]
    for i in range(num):
        S,k=next(it),next(it);rules.append([(next(it)<<1)+next(it) for j in range(k)])
    rem=[];used=[];nodes=0
    def red(v,b):
        for p,row in b:
            if v&p:v^=row
        return v
    def ext(b,eq):
        r=red(eq,b)
        if r==1:return None
        if not r:return b
        return sorted([*b,(1<<(r.bit_length()-1),r)],reverse=True)
    def dfs(b,rs):
        nonlocal nodes
        nodes+=1
        best=None;act=[]
        for i in rs:
            extras=[];bad=False
            for v in rules[i]:
                z=red(red(v,b),extras)
                if z==1:bad=True;break
                if z:extras=ext(extras,z)
            if bad:continue
            if not extras:
                used.append(i);return ['covered',i]
            act.append(i)
            if best is None or len(extras)<len(best[0]):
                best=(extras,i)
        if best is None:
            rem.append([eq for _,eq in b]);return ['remainder',len(rem)-1]
        extras,i=best;used.append(i)
        children=[]
        for p,v in extras:
            children.append(dfs(ext(b,v^1),act))
            b=ext(b,v);assert b is not None
        return ['branch',i,[v for p,v in extras],children]
    tree=dfs([],list(range(num)))
    print(n,'nodes',nodes,'remainder cosets',len(rem),'uncovered',sum(1<<(dim-len(x)) for x in rem),'used rules',len(set(used)),flush=True)
    (d/('quartic-double-tree-'+str(n)+'.json')).write_text(json.dumps(dict(tree=tree,remaining=rem),separators=(',',':')))
run(d/sys.argv[1])
