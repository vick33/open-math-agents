from pathlib import Path
import json,sys
d=Path(__file__).parent
def gen(name,output):
    it=iter(map(int,(d/('quartic-double-'+name+'.txt')).read_text().split()));n,m,k,num=(next(it) for i in range(4))
    edges=[tuple(next(it) for i in range(3)) for j in range(m)]
    tree=json.loads((d/('quartic-double-tree-'+str(n)+'.json')).read_text())['tree']
    stable=[]
    for j in range(num):
        S,r=next(it),next(it);stable.append(S)
        for a in range(2*r):next(it)
    used=set()
    def gather(t):
        if t[0]=='remainder':return
        used.add(t[1])
        if t[0]=='branch':
            for c in t[3]:gather(c)
    gather(tree);indices=sorted(used);renum={v:i for i,v in enumerate(indices)}
    sur=[]
    edges=[(u,v,(1<<(c+1) if c>=0 else 0)) for u,v,c in edges]
    data=[]
    for idx in indices:
        S=stable[idx];coords=[None]*n
        rest={u for u in range(n) if not(S>>u&1)}
        while rest:
            root=max(rest);rest.remove(root);queue=[root];path={root:0};par={root:0};bip=True
            for u in queue:
                for a,b,w in reversed(edges):
                    if u not in (a,b):continue
                    v=b if a==u else a
                    if S>>v&1:continue
                    if v not in par:
                        path[v]=path[u]^w;par[v]=1-par[u];queue.append(v);rest.remove(v)
                    elif par[v]==par[u]:bip=False
            for u in par:coords[u]=(par[u]^(0 if bip else path[u]),not bip)
        rows=[]
        for u,v,g in edges:
            a,b=coords[u],coords[v]
            if a is None or b is None:rows.append(int(a is None and b is None));continue
            if a[1]!=b[1]:rows.append(1);continue
            rows.append(a[0]^b[0]^(g if a[1] else 0)^1)
        assert 1 not in rows;data.append(rows)
        sur.append('#['+','.join('none' if p is None else 'some ('+str(p[0])+','+str(p[1]).lower()+')' for p in coords)+']')
    data.append([c for u,v,c in edges])
    def witness(facts,targets):
        basis={}
        for i,v in enumerate(facts):
            coeff=1<<i
            while v:
                bit=v.bit_length()-1
                if bit not in basis:basis[bit]=(v,coeff);break
                w,c=basis[bit];v^=w;coeff^=c
        ans=[]
        for v in targets:
            c=0
            while v:
                w,b=basis[v.bit_length()-1];v^=w;c^=b
            ans.append(c)
        return ans
    def leaf(i,facts):return '(.leaf '+str(i)+' ['+','.join(map(str,witness(facts,data[i])))+'])'
    def convert(t,facts):
        if t[0]=='remainder':return leaf(len(indices),facts)
        idx=renum[t[1]]
        if t[0]=='covered':return leaf(idx,facts)
        def split(j,fs):
            if j==len(t[2]):return leaf(idx,fs)
            eq=t[2][j]
            return '(.split '+str(eq)+' '+split(j+1,[eq]+fs)+' '+convert(t[3][j],[eq^1]+fs)+')'
        return split(0,facts)
    defs='\n'.join('private def pat'+str(i)+' : Pattern := '+p for i,p in enumerate(sur))
    goals='['+','.join('pat'+str(i) for i in range(len(sur)))+']'
    es='['+','.join('⟨'+str(u)+','+str(v)+','+str(c)+'⟩' for u,v,c in edges)+']'
    cert=convert(tree,[])
    txt=f"""import QuarticPatterns
namespace QuarticDouble{n}
open QuarticAffine
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def edges : List Edge := {es}
{defs}
private def patterns : List Pattern := {goals}
private def certificate : ProofTree := {cert}

private theorem checked : certificate.check (goalsFor edges patterns) [] = true := by decide +kernel

theorem connected_three_colorable (x : ℕ → Bool) (hc : (doubleGraph {n} {k} x edges).Connected) :
    (doubleGraph {n} {k} x edges).Colorable 3 :=
  coloring_of_check _ _ _ _ _ certificate checked (nonzero_of_connected _ _ (by decide) _ _ hc)
#print axioms connected_three_colorable
end QuarticDouble{n}
"""
    output.write_text(txt,encoding='utf-8');print(n,len(txt),'templates',len(sur))
for name,n in [('brinkmann',21),('dodeca',25)]:gen(name,Path(sys.argv[1])/('QuarticDouble'+str(n)+'.lean'))
