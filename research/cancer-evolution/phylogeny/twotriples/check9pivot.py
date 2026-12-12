"""Independently verify solver witnesses and both assignments of the exceptional leaf."""
from tree_mixed import count
from indten import verify
from pathlib import Path
import sys
def regular(rows):
    return [''.join(str(sorted(u for u in set(c) if c.count(u)>1 and u!='.').index(s)) if c.count(s)>1 and s!='.' else '.' for s,c in zip(x,zip(*rows))) for x in rows]
def validate(fname):
    data=Path(fname).read_text().splitlines()
    for i,line in enumerate(data):
        if ' FOUND ' not in line:continue
        n,k,g=map(int,line.split()[0].split(','))
        rows=regular(data[i+1:i+1+n])
        assert all(len(s)==6 for s in rows)
        p=[len(set(c)-{'.'}) for c in zip(*rows)]
        assert p.count(2)>=5 and 2<=min(p) and max(p)<=3
        assert all(len(set(c)-{'.'})+c.count('.')<=5 for c in zip(*rows))
        x=[s[0] for s in rows]
        assert min(x.count(u) for u in set(x)-{'.'})==k and x.count('.')==g
        a=count(rows)
        b=[count(rows[:i]+rows[i+1:])[0] for i in range(n)]
        print(line,rows,a,b,flush=True)
        assert not a[0] and min(a[1:])>0
        if n<=9:assert verify(rows)==a
        if g==1:
            for u in sorted(set(x)-{'.'}):
                c=[(u if s[0]=='.' else s[0])+s[1:] for s in rows]
                print('extend',u,count(c),flush=True)
if __name__=='__main__':validate(sys.argv[1])
