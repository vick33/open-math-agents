"""Audit pivot orbits by enumerating the three disjoint blocks and testing terminal edges."""
from pathlib import Path
from itertools import combinations
from tempfile import TemporaryDirectory
import sys
from math import prod,factorial
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'profile'))
from shapes import write_shapes
def family(n):
    M=(1<<n)-1
    for h in range(3):
        for holes in combinations(range(n),h):
            G=sum(1<<j for j in holes)
            x=M^G
            u=x
            while u:
                v=x^u
                if u.bit_count()>=2 and v.bit_count()>=4:
                    b=v
                    while b:
                        c=v^b
                        if u<b<c and min(b.bit_count(),c.bit_count())>=2:
                            yield u,b,c
                        b=(b-1)&v
                u=(u-1)&x
def pivot(n):
    from collections import Counter
    result=[]
    with TemporaryDirectory() as d:
        shapes=write_shapes(n,Path(d))
        assert sum(factorial(n)//order for p,order in shapes)==prod(range(1,2*n-4,2))
        F=set(family(n))
        for p,order in shapes:
            lines=p.read_text().splitlines()
            _,_,*splits=map(int,lines[0].split())
            def displays(a,U):
                b=U^a
                return any((not(a&s) and not(b&~s)) or (not(b&s) and not(a&~s)) for s in splits)
            bad={B for B in F if sum(displays(x,sum(B)) for x in B)<2}
            perms=[]
            for row in lines[1:]:
                g=list(map(int,row.split()))
                m=[0]*(1<<n)
                for x in range(1,len(m)):m[x]=m[x&(x-1)]|1<<g[(x&-x).bit_length()-1]
                perms.append(m)
            assert len(perms)==order
            q=len({min(tuple(sorted((m[a],m[b],m[c]))) for m in perms) for a,b,c in bad})
            result.append(q)
    print(n,len(F),result,sum(result),flush=True)
    return result
if __name__=='__main__':
    expected={n:pivot(n) for n in range(6,10)}
    for path in ('allpivot.log','singlepivot.log'):
        for line in Path(path).read_text().splitlines():
            tokens=line.split()
            if len(tokens)==10 and tokens[3]=='NONE':
                n=int(tokens[0].split(',')[0])
                assert int(tokens[4])==expected[n][int(tokens[1].split('-')[1])]
