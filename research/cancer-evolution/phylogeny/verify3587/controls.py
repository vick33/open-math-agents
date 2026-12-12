from independent import by_trees
from pathlib import Path
from subprocess import check_output
for f in sorted(Path('7').glob('shape-*.txt')):
    head,*table=check_output(['./partial',str(f),'5','6'],text=True).splitlines()
    assert head.startswith('FOUND ') and len(table)==7
    cols=[]
    for s in zip(*table):
        blocks=[sum(1<<j for j,t in enumerate(s) if t==c) for c in sorted(set(s)) if s.count(c)>1]
        assert len(blocks)==2
        cols.append(blocks)
    counts=by_trees(6,cols)
    assert len(counts)==8 and counts[0]==0 and min(counts[1:])>0
    print(f,head,table,counts)
