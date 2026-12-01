"""Generate a Lean proof tree for the A402276 cap; all pruning is replayed by the Lean kernel."""
from pathlib import Path
import sys
import re
import os
PRIMES = [2,3,5,7,11,13,17,19,23,29,31,37]
K = 75
def cluster(seq, p, residue):
    out=[]
    for x in seq:
        if x % p == residue: continue
        if out and x-out[-1] > 10: break
        out.append(x)
    return out
def nums(seq):
    return '['+','.join(map(str,seq))+']'
def generate():
    lines=['namespace Cluster10','set_option maxRecDepth 10000','set_option maxHeartbeats 4000000']
    counter=0
    def node(u, level):
        nonlocal counter
        ident=counter
        counter+=1
        p=PRIMES[level]
        children = {}
        for r in range(1,p):
            v=cluster(u,p,r)
            if len(v)>=K:
                children[r]=node(v,level+1) if level+1<len(PRIMES) else None
        sequence=f'v{ident}'
        if ident:
            lines.append(f'private def {sequence} : List ℕ := {nums(u)}')
        else:
            sequence='(List.range 741)'
        this='class75_check' if not ident else f'c{ident}'
        lines.append(('theorem')+
            f' {this} : classify 75 {sequence} {nums(PRIMES[level:])} = true := by')
        lines.append(f'  apply class_node 75 {sequence} {p} {nums(PRIMES[level+1:])} {nums(children)}')
        lines.append('  · decide +kernel')
        if not children:
            lines.append('  · simp')
        else:
            lines.append('  · intro r hr')
            lines.append('    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr')
            lines.append('    rcases hr with '+' | '.join(['rfl']*len(children)))
            lines.extend('    '+('· ' if len(children)>1 else '')+(f'exact c{nid}' if nid is not None else 'decide +kernel') for nid in children.values())
        return ident
    node(list(range(741)),0)
    lines.append('end Cluster10')
    return '\n'.join(lines)+'\n'
if __name__ == '__main__':
    source = Path(__file__).with_name('ClusterClass.lean').read_text()
    work = Path(__file__).with_name('cluster-audit')
    work.mkdir(exist_ok=True)
    (work/'ClusterClass.lean').write_text(source)
    raw = generate()
    opts = raw.split('private def ',1)[0].split('namespace Cluster10\n',1)[1]
    chunks = re.split(r'(?=private def v[0-9]+|theorem class75_check)',raw[len('namespace Cluster10\n'+opts):].removesuffix('end Cluster10\n'))
    chunks = [c for c in chunks if c.strip()]
    prev='ClusterClass'
    names = [prev]
    batch = int(os.environ.get('CLUSTER_CHUNK',32))
    for j in range(0,len(chunks),batch):
        nm = 'ClusterShape'+str(j//batch).zfill(3)
        (work/(nm+'.lean')).write_text('import '+prev+'\nnamespace Cluster10\n'+opts+''.join(chunks[j:j+batch])+'end Cluster10\n')
        prev=nm
        names.append(nm)
    (work/'class-modules.txt').write_text('\n'.join(names)+'\n')
    print(len(chunks),'nodes in',len(names),'modules')
