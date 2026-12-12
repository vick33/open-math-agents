"""Independent raw 12-row decoder and admissibility tests. Pass audited run.py as argv[1]."""
import runpy, sys
from random import Random
from itertools import chain
import numpy as np
ns=runpy.run_path(sys.argv[1])
rng=Random(3450)

def expand(a,b,n):
    ds=[]
    for i in range(n):
        a,d=divmod(a,b)
        ds.append(d)
    return ds

def decode(p,i):
    if p==0:
        return [4+i//4**11]+expand(i,4,11)
    if p==1:
        if i<5**11:
            return [5]+expand(i,5,11)
        h,r=divmod(i-5**11,5**9)
        near=3+(h%4)//2
        far=h%2
        u,v=(near,far) if h<4 else (far,near)
        return [6,u]+expand(r,5,9)+[v]
    if p==2:
        h,r=divmod(i,4**10)
        ordinary=expand(r,4,10)
        if h<11:
            j=h
            l=6
        else:
            j=0 if h<13 else 10
            l=4+((h-11)%2)
        ordinary.append(l)
        ordinary[j],ordinary[-1]=ordinary[-1],ordinary[j]
        return [6]+ordinary
    return [4]+expand(i,5,11)

def valid(p,x):
    if p==2:return True
    if p==3:
        if sum(d>=3 for d in x)<3:return False
        runs=''.join('X' if d==4 else 'o' if d==3 else ' ' for d in x)
        return all('X' in s for s in (runs+runs[0]).split())
    if x[0]==[5,6][p] and not (min(x[1],x[-1])<=1 and max(x[1],x[-1])>=3):return False
    if p==0:return True
    if max(x[1:])<3:return False
    for j in range(1,12):
        a,b=sorted([x[j-1],x[(j+1)%12]])
        if x[j]==4 and a>=2:return False
        if x[j]==3 and b<3 and a<2:return False
    return True

for p,(size,block) in enumerate([(2*4**11,4**11),(5**11+8*5**9,5**9),(15*4**10,4**10),(5**11,5**10)]):
    assert ns['sizes'][p]==size
    places=set(rng.randrange(size) for _ in range(50000))
    for j in range(0,size+1,block):
        places.update(i for i in range(j-2,j+3) if 0<=i<size)
    a=np.array(sorted(places),dtype=np.int32)
    expected=[decode(p,int(i)) for i in a]
    x=ns['words'](p,a)
    assert np.array_equal(x.T,expected)
    assert np.array_equal(ns['address'](p,x),a)
    m=np.array([valid(p,row) for row in expected])
    assert np.array_equal(ns['admissible'](p,x),m)
    print(p,len(a),sum(map(int,m)))
