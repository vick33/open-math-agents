from indten import lowroot,verify,literal_eval,Path,combinations,product
from tree_mixed import count
for fname in ('tensearch.log','fullrow.log'):
    orig=literal_eval(Path(fname).read_text().splitlines()[1])
    edits=[(i,j) for i,x in enumerate(orig) for j,c in enumerate(x[:5]) if c=='.' and x.count('.')>1]
    for k in (1,2,3):
        for cells in combinations(edits,k):
            for vals in product('01',repeat=k):
                rows=orig.copy()
                for (i,j),v in zip(cells,vals):rows[i]=rows[i][:j]+v+rows[i][j+1:]
                if min(x.count('.') for x in rows)<1:continue
                roots=[r for r,z in enumerate(rows) if z.count('.')==1 and z[-1]!='.' and sum(x[z.index('.')]=='.' for x in rows)<=2]
                if not roots:continue
                a=count(rows)
                if a[0] or not min(a[1:]):continue
                b=[count(rows[:i]+rows[i+1:])[0] for i in range(len(rows))]
                if min(b):
                    print(rows,a,b,flush=True)
                    assert verify(rows)==a
                    for r in roots:lowroot(rows,r)
                    raise SystemExit(0)
print('no control from these changes')
