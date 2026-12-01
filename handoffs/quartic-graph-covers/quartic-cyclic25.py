from pathlib import Path
import runpy,json
d=Path(__file__).parent
gs=json.loads((d/'quartic-base-data.json').read_text())
g=gs['dodeca'][0];blocks=list(map(set,g['blocks']))
R=[v//10*10+(v+2)%10 for v in range(20)]
R += [20+blocks.index({R[v] for v in a}) for a in blocks]
o=runpy.run_path(str(d/'beauty-quartic-orbits-retry.py'))['edge_orbits']([tuple(e) for e in g['representative']['edges']],R)
cl=[-1]*25;slot=[-1]*25;num=0
for v in range(25):
    if cl[v]>=0:continue
    u=v
    for j in range(5):cl[u]=num;slot[u]=j;u=R[u]
    assert u==v;num+=1
eds=[(cl[a[0][0]],cl[a[0][1]],(slot[a[0][1]]-slot[a[0][0]])%5) for a in o]
dsu=list(range(num));tree=[]
def f(i):
    while dsu[i]!=i:i=dsu[i]
    return i
for j,(u,v,x) in enumerate(eds):
    if f(u)!=f(v):tree.append(j);dsu[f(u)]=f(v)
shift={0:0}
while len(shift)<num:
    n=len(shift)
    for i in tree:
        u,v,x=eds[i]
        if u in shift:shift[v]=(shift[u]+x)%5
        elif v in shift:shift[u]=(shift[v]-x)%5
    assert len(shift)>n
eds=[(u,v,(x+shift[u]-shift[v])%5) for u,v,x in eds]
pos=[(slot[v]-shift[cl[v]])%5 for v in range(25)]
quot=[]
for j,(a,(u,v,x)) in enumerate(zip(o,eds)):
    assert all(cl[s]==u and cl[t]==v and (pos[t]-pos[s])%5==x for s,t in a)
    quot.append((u,v,x,int(j not in tree)))
with (d/'quartic-cyclic25.txt').open('w') as fout:
    print(num,len(eds),file=fout)
    for e in quot:print(*e,file=fout)
print('quotient coordinates certified:',quot)
