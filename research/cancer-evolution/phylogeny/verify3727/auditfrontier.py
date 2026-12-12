import json
from pathlib import Path
for n,stem,s,p,c in [(9,'low9',6,11744,7638),(10,'../verify3587/frontier10',11,90325,86722)]:
 d=json.loads(Path(stem+'.json').read_text())
 assert (d['taxa'],d['states_at_most'],d['cover_solvers'])==(n,5,2)
 assert d['maximum' if n==10 else 'low_pivot_exclusion_threshold']==7
 rows=d['shapes']
 assert sorted(r['shape'] for r in rows)==list(range(s))
 assert sorted([json.loads(z) for z in Path(stem+'.log').read_text().splitlines()],key=lambda r:r['shape'])==sorted(rows,key=lambda r:r['shape'])
 for field,want in [('pivot_orbits',p),('cover_checks',c)]:
  assert sum(r[field] for r in rows)==d[field]==want
 assert all(r['projection_checks']==(1 if n==9 and r['shape'] in (0,3) else 128) for r in rows)
 if n==10:
  witness=d['lower_bound']
  assert witness['full']==0 and len(witness['deletions'])==7 and min(witness['deletions'])>0
 print(n,s,p,c,'pass')
