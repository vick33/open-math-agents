"""Reference-tree cover and independent universe counts on six through ten leaves."""
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from pathlib import Path
from math import prod,factorial
from subprocess import check_output
from shapes import write_shapes
def pairs(n):
    X=(1<<n)-1
    for h in range(min(n-4,3)+1):
        for holes in combinations(range(n),h):
            m=X^sum(1<<j for j in holes)
            x=(m-1)&m
            while x:
                y=x^m
                if x<y and min(x.bit_count(),y.bit_count())>=2:yield x,y
                x=(x-1)&m
def one(job):
    n,path=job
    lines=path.read_text().splitlines()
    nn,order,*splits=map(int,lines[0].split())
    assert nn==n and len(lines)==order+1
    # A partial split is displayed iff some edge separates its two sides.
    bad=set()
    for x,y in pool[n]:
        if not any((not (x&~s) and not (y&s)) or (not (y&~s) and not (x&s)) for s in splits):
            bad.add((x,y))
    base=len(pool[n])-len(bad)
    maps=[]
    for ln in lines[1:]:
        perm=list(map(int,ln.split()))
        image=[0]*(1<<n)
        for t in range(1,len(image)):
            image[t]=image[t&(t-1)]|1<<perm[(t&-t).bit_length()-1]
        maps.append(image)
    orbits=0
    while bad:
        x,y=bad.pop()
        orbits+=1
        for p in maps:bad.discard(tuple(sorted((p[x],p[y]))))
    out=check_output(['./partial',str(path),'5',str({7:7,8:6}.get(n,5))],text=True).split()
    assert out[0]=='NONE',out
    a,b,c,d=map(int,out[1:])
    assert (a,c,d)==(orbits,len(pool[n]),base)
    print(n,path.stem,a,b,c,d,flush=True)
    return (a,b)
if __name__=='__main__':
    pool={}
    work=[]
    for n in range(6,11):
        folder=Path(str(n))
        folder.mkdir(exist_ok=True)
        shapes=write_shapes(n,folder)
        assert sum(factorial(n)//order for p,order in shapes)==prod(range(1,2*n-4,2))
        pool[n]=list(pairs(n))
        work.extend((n,p) for p,order in shapes)
    with ThreadPoolExecutor(max_workers=4) as executor:
        done=list(executor.map(one,work[::-1]))
    print('TOTAL',len(work),sum(a for a,b in done),sum(b for a,b in done))
