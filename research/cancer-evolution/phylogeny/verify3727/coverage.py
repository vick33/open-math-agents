"""Reconstruct expected problem names from the proof ranges, independently of check.py."""
from itertools import product
from collections import Counter
import ast,sys
def expected():
    for k in (6,7):
        for n in range(5 if k==7 else 11,30):
            for m,p,g in product(range(2,6),range(2,6),range(3)):
                if p<m or p+m<k+1:continue
                yield 'partial',('ordinary',k,n,p,m,g)
                if k==7 and g<=1:
                    if 11<=n<=20:yield 'partial',('special',k,n,p,m,g)
                    if n==10:yield 'ten',('binary-special',m,p,g)
    yield 'ten',('binary-double',)
    for k in (7,8,9):
        for n in range(10 if k==7 else 11,3*k-int(k==7)):
            for a,b,c in product(range(5),repeat=3):
                if a+b+c==k-1 and a<=b<=c and n<=(19 if k==7 else (3*k+1)//2):
                    yield ('ten',('T',(a,b,c))) if n==10 else ('ternary',('T',k,n,(a,b,c)))
                if a+b+c!=k-2:continue
                for flag in (0,1):
                    if flag==0 and (a>3 or c):continue
                    if flag==1 and (b>3 or b+c>4 or (b+c==4 and n>19)):continue
                    yield ('ten',('J',flag,(a,b,c))) if n==10 else (('one' if flag else 'two'),('J',flag,k,n,(a,b,c)))
    yield 'joint',('covered',11)
    for a,b,h in product(range(2,8),range(2,8),range(3)):
        if a<=b and a+b<=9:yield 'joint',('endpoints',a,b,h)
    for n in (11,12,13):
        for d in (0,1):yield 'individual',('covered',n,d)
        for key in ('rootinA','largeaway','smallrootclass'):yield 'individual',(key,n)
    for key in ('largeY','oneroot','essentialleaves'):yield 'individual',(key,11)

def read(filename):
    seen={}
    indices=set()
    for line in open(filename):
        if line.startswith(('PASS','ALL')):continue
        fam,index,problem,n,status,seconds=line.strip().split()
        key=(fam,ast.literal_eval(problem))
        assert key not in seen and (fam,index) not in indices
        assert status==('SAT' if key==('joint',('endpoints',2,2,2)) else 'UNSAT')
        seen[key]=(int(n),status)
        indices.add((fam,index))
    return seen

if __name__=='__main__':
    E=set(expected())
    assert len(E)==1289
    print('Expected',Counter(fam for fam,case in E))
    seen={}
    for path in sys.argv[1:]:
        if path=='--partial':continue
        part=read(path)
        assert not part.keys()-E,part.keys()-E
        for key in part.keys()&seen.keys():
            assert part[key]==seen[key]
        print(path,len(part),'matched,',len(part.keys()&seen.keys()),'repeated')
        seen.update(part)
    print('Unique',len(seen),'remaining',Counter(f for f,k in E-seen.keys()))
    if '--partial' not in sys.argv:
        assert set(seen)==E
        print('ALL 1289 MATCH')
