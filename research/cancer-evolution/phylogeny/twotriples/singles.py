"""Identify individually forbidden endpoints in known examples."""
from itertools import combinations
from tree_mixed import count
from ast import literal_eval
from pathlib import Path
from collections import Counter
import re
def cert(rows):
    n=len(rows)
    ans=count(rows)
    if ans[0] or not min(ans[1:]):return
    I=[i for i,c in enumerate(zip(*rows)) if len(set(c)-{'.'})==3]
    if len(I)!=1:return
    i=I[0]
    ords=[x[:i]+x[i+1:] for x in rows]
    if any(len(set(c)-{'.'})!=2 or c.count('.')>3 for c in zip(*ords)):return
    if sum(x[i]=='.' for x in rows)>2:return
    ds=[]
    for z in sorted(set(x[i] for x in rows)-{'.'}):
        R=[r+('.' if x[i]=='.' else str(int(x[i]==z))) for r,x in zip(ords,rows)]
        ds.append(count(R)[0])
    return ds
if __name__=='__main__':
    num=Counter()
    for path in Path().glob('*.log'):
        if path.stat().st_size>1000000:continue
        txt=path.read_text(encoding='utf-8-sig',errors='ignore').replace(chr(0),'')
        for s in re.findall(r"\['[.012]{6}'(?:, '[.012]{6}')+\]",txt):
            rows=literal_eval(s)
            if len(rows)>10:continue
            ds=cert(rows)
            if ds is None:continue
            num[len(rows),ds.count(0)]+=1
            if min(ds):print(path.name,len(rows),rows,ds,flush=True)
    print(num)
