"""Replay the outstanding low-column positive control against saved row-minimal witnesses."""
from indten import verify,Case,distinct,retain,Solver,lowroot
from itertools import product
from ast import literal_eval
from pathlib import Path
import re
def control(rows):
    n=len(rows)
    triple=[j for j,c in enumerate(zip(*rows)) if len(set(c)-{'.'})==3]
    if len(triple)!=1:return False
    t=triple[0]
    rows=[r[:t]+r[t+1:]+r[t] for r in rows]
    roots=[i for i,r in enumerate(rows) if r.count('.')==1 and r[-1]!='.' and sum(x[r.index('.')]=='.' for x in rows)<=2]
    if not roots:return False
    g=distinct(Case(n))
    for k in range(-1,n-1):retain(g,k)
    for k in range(n-2):g.lex(*[[g.L(v,r) for v in range(13)] for r in (k,k+1)])
    with Solver(name='cadical195',bootstrap_with=g.cnf) as s:
        for i in roots:
            root=rows[i]
            j=root.index('.')
            order=[c for c in range(5) if c!=j]
            for flip,rev in product([0,1],repeat=2):
                T=[root[-1]]+sorted(set('012')-{root[-1]},reverse=rev)
                data=[]
                for l,r in enumerate(rows):
                    if l==i:continue
                    y=''.join('.' if r[c]=='.' else str(int(r[c]!=root[c])) for c in order)
                    y+='.' if r[j]=='.' else str(int(r[j])^flip)
                    y+='.' if r[-1]=='.' else str(T.index(r[-1]))
                    data.append(y)
                data.sort(key=lambda y:tuple(-int(c==str(k)) for c,u in zip(y,g.w) for k in range(len(u))))
                fix=[g.L(v,l)*(1 if c==str(k) else -1) for l,row in enumerate(data) for c,vs in zip(row,g.w) for k,v in enumerate(vs)]
                if s.solve(assumptions=fix):
                    W=data+['0000.0']
                    a=verify(W)
                    b=[verify(W[:r]+W[r+1:])[0] for r in range(n)]
                    print(n,len(g.cnf),'SAT',W,a,b,flush=True)
                    assert not a[0] and min(a[1:]+b)>0
                    lowroot(W,n-1)
                    return True
    return False
if __name__=='__main__':
    data=Path('morecheck.log').read_text(encoding='utf-8-sig')
    examples=[literal_eval(z) for z in re.findall(r"\['[.012]{6}'(?:, '[.012]{6}')+\]",data)]
    assert any([control(rows) for rows in examples])
