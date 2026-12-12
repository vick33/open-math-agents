"""Add two elementary tests to the original integer disk calculation."""
from fractions import Fraction as Q
from pathlib import Path
import runpy,hashlib
here=Path(__file__).parent
text=(here/'collar.py').read_text()
assert hashlib.sha256((here/'ururk-1.md').read_bytes()).hexdigest()=='b710fba259fda4c60de490c622e2e53597f4af7c39843ead16510c8ef5cd5923'
assert text==(here/'ururk-1.md').read_text().split('```python\n')[2].split('```')[0]
old='            return Tile(x,y,d,c,small,large)'
new='''            if y==0 and x+d<=-S:
                while small>=2 and ok(small//2):
                    small//=2
            return Tile(x,y,d,c,small,large)'''
assert text.count(old)==1
ns={'__name__':'audit'}
exec(compile(text.replace(old,new),'refined collar','exec'),ns)
ns['mesh']()
ns['match_mesh']()
ns['cut_test']()
S,T=ns['S'],ns['T']
pos=[(t.x-S,t.x+t.d-S,t) for t in ns['tiles'] if not t.y and t.x>=S]
neg=[(-S-t.x-t.d,-S-t.x,t) for t in ns['tiles'] if not t.y and t.x+t.d<=-S]
limits=[S*S,S*S]
length=0
for l,r,u in pos:
    for m,n,v in neg:
        a,b=max(l,m),min(r,n)
        if b<=a:continue
        length+=b-a
        assert u.g.y>u.small and v.g.y>v.small
        score=(2*S+a)*(v.g.y-v.small)-b*(u.g.y+u.small)
        limits[0]=min(limits[0],score)
        if 50*a<S and 100*b>S:
            limits[1]=min(limits[1],score)
assert length==S//4-T
assert limits[0]>0 and 50*limits[1]>S*S
print('Scaled lower bounds, whole band and inner band, millionths',*[v*10**6//(S*S) for v in limits])
# Verify the elementary tail estimates at their starting indices.
assert Q(1,100)*Q(1,50)*Q(1,4)*Q(50,51)**63 > Q(27,5)*Q(4,5)**61
assert 1-Q(100,101)**2>Q(19,1000)
assert Q(1,100)**2*Q(19,1000)*Q(1,4)*Q(50,51)**83>Q(27,5)*Q(4,5)**82
a=runpy.run_path(str(here/'threshold.py'))['g']
for i in range(1,84):
    if i==2:assert a[i]==a[i+1]
    else:assert (-1)**(i+1)*(a[i]-a[i+1])>0
assert all(a[i]>a[i+2] for i in range(1,83))
print('All exact finite and contour comparisons passed')
