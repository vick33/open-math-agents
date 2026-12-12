"""Direct validation of the four-ordinary-column controls."""
from pathlib import Path
from check9pivot import regular
from singles import cert
from indten import verify
from tree_mixed import count
data=Path('few.log').read_text().splitlines()
for i,line in enumerate(data):
    if 'FOUND' not in line:continue
    n=int(line.split(',')[0])
    rows=regular(data[i+1:i+1+n])
    a=count(rows)
    assert a==verify(rows) and a[0]==0 and min(a[1:])>0
    d=cert(rows)
    assert min(d)>0
    for j in range(3):
        F=[str(int(r[0]==str(j)))+r[1:] if r[0]!='.' else r for r in rows]
        assert count(F)[0]==verify(F)[0]==d[j]
    b=[count(rows[:i]+rows[i+1:])[0] for i in range(n)]
    print(rows,a,d,b,flush=True)
