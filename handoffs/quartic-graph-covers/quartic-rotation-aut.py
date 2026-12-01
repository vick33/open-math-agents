from pathlib import Path
import json
d=Path(__file__).parent
gs=json.loads((d/'quartic-base-data.json').read_text())
def all_auto(g,prime):
    n=g['n'];adj=[set() for i in range(n)]
    for u,v in g['edges']:adj[u].add(v);adj[v].add(u)
    autos=[]
    def visit(mapping,unused):
        if not unused:autos.append(tuple(mapping[i] for i in range(n)));return
        options=[]
        for i in range(n):
            if i in mapping:continue
            compatible=[u for u in unused if all((t in adj[i])==(w in adj[u]) for t,w in mapping.items())]
            options.append((len(compatible),i,compatible))
        _,i,cands=min(options)
        for u in cands:
            mapping[i]=u;visit(mapping,unused-{u});del mapping[i]
    visit({},set(range(n)))
    unit=tuple(range(n))
    def comp(p,q):return tuple(q[i] for i in p)
    def invert(p):return tuple(p.index(i) for i in range(n))
    def subgroup(p):
        cs={unit};x=p
        while x not in cs:cs.add(x);x=comp(x,p)
        return frozenset(cs)
    subs={s for p in autos if len(s:=subgroup(p))==prime}
    H=next(iter(subs));orbit={frozenset(comp(comp(invert(a),x),a) for x in H) for a in autos}
    assert orbit==subs
    print(n,'automorphisms',len(autos),'order',prime,'subgroups',len(subs),'conjugacy orbits',1)
    return dict(order=len(autos),base_symmetry_prime=prime,number_of_subgroups=len(subs),conjugacy_orbits=1)
res={str(n):all_auto(g,k) for n,g,k in [(21,gs['brinkmann'],7),(25,gs['dodeca'][0]['representative'],5)]}
(d/'quartic-rotation-aut-groups.json').write_text(json.dumps(res))
