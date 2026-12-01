from pathlib import Path
import sys
d=Path(__file__).parent
src=(d/'quartic-lean-cert.py').read_text(encoding='utf-8')
src=src.replace('    data=[]','''    raw_edges=[(u,v,1<<(i+1)) for i,(u,v,c) in enumerate(edges)]
    poles=[None]*n;poles[0]=0
    while None in poles:
        old=poles[:]
        for (u,v,c),(_,_,a) in zip(edges,raw_edges):
            if c:continue
            if poles[u] is not None:poles[v]=poles[u]^a
            elif poles[v] is not None:poles[u]=poles[v]^a
        assert poles!=old
    change=[0]*k
    for (u,v,c),(_,_,a) in zip(edges,raw_edges):
        if c:change[c.bit_length()-2]=a^poles[u]^poles[v]
        else:assert a^poles[u]^poles[v]==0
    def transform(c):
        value=c&1
        for i,col in enumerate(change):
            if c>>(i+1)&1:value^=col
        return value
    data=[]''')
src=src.replace('        sur.append(','''        coords=[None if p is None else (transform(p[0])^(poles[i] if p[1] else 0),p[1]) for i,p in enumerate(coords)]
        sur.append(''')
src=src.replace("str(eq)+' '+split","str(transform(eq))+' '+split")
src=src.replace('for u,v,c in edges)+', 'for u,v,c in raw_edges)+')
src=src.replace('namespace QuarticDouble{n}','namespace QuarticRawDouble{n}').replace('end QuarticDouble{n}','end QuarticRawDouble{n}')
src=src.replace('private def patterns : List Pattern := {goals}','private def patterns : List Pattern := {goals}\nprivate def poles : Array ℕ := #[{",".join(map(str,poles))}]')
src=src.replace('goalsFor edges patterns','rawGoals edges patterns poles').replace('doubleGraph {n} {k}','doubleGraph {n} {m}')
src=src.replace('coloring_of_check _ _ _ _ _ certificate checked (nonzero_of_connected _ _ (by decide) _ _ hc)','connected_raw _ _ (by decide) _ _ _ _ certificate checked hc')
src=src.replace("('QuarticDouble'+str(n)","('QuarticRawDouble'+str(n)")
exec(compile(src,str(d/'quartic-lean-cert.py'),'exec'))
