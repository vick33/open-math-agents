"""Audit the finished solver logs and the thirteen-leaf example by a second tree count."""
from pathlib import Path
from ast import literal_eval
from itertools import combinations
def completions(rows,omit):
    # All edge cuts allowed by retained columns. Orient away from the first leaf.
    n=len(rows)
    full=(1<<n)-1
    allowed=set(range(2,1<<n,2))
    for j,c in enumerate(zip(*rows)):
        if j==omit:continue
        blocks=[sum(1<<i for i,v in enumerate(c) if v==z) for z in set(c)-{'.'}]
        for x,y in combinations(blocks,2):
            # For a feasible edge, some block must be entirely on one side.
            allowed={a for a in allowed if (a&x in (0,x)) or (a&y in (0,y))}
    # Ordered child pairs at each binary branching, then remove the ordering factor.
    d={}
    for x in sorted(allowed,key=int.bit_count):
        if not x&(x-1):d[x]=1
        else:
            d[x]=sum(count*d.get(x^y,0) for y,count in d.items() if x&y==y)
    total=d.get(full^1,0)
    assert total%(1<<(n-2))==0
    return total>>(n-2)
def run():
    data=Path('highlinux.log').read_text(encoding='utf-8-sig').splitlines()
    assert data[0].split()[:5]==['14','kissat404','0','16732','False']
    assert data[1].split()[:5]==['13','kissat404','0','16145','True']
    rows=literal_eval(data[2])
    assert len(rows)==13 and all(len(r)==6 and '.' in r for r in rows)
    for j,c in enumerate(zip(*rows)):
        states=set(c)-{'.'}
        assert len(states)==2+(j==5) and min(c.count(v) for v in states)>=2
        assert len(states)+c.count('.')<=5
    totals=[completions(rows,k) for k in range(-1,6)]
    assert totals==literal_eval(data[3].removeprefix('deleting columns '))
    assert totals[0]==0 and min(totals[1:])>0
    print('Independent labelled tree counts',totals)
    cases={}
    for name in ['sat15.log','sat15odd.log']:
        for line in Path(name).read_text(encoding='utf-8-sig').splitlines():
            if line.startswith('profiles'):continue
            k=int(line.split()[0])
            assert k not in cases and line.split()[-2]=='False'
            cases[k]=int(line.split()[-3])
    assert sorted(cases)==list(range(12))
    print('All twelve fifteen-taxon cases excluded',sorted(cases.items()))
if __name__=='__main__':run()
