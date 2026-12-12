"""Enumerate labelled five-position marker paths independently of path_bound.py."""
from itertools import combinations,product
def domain(i):
    mandatory={i,i+1}
    if i==1:mandatory.add(0)
    if i==3:mandatory.add(5)
    for sz in range(3):
        for gap in combinations(sorted(set(range(6))-mandatory),sz):
            yield set(range(i+1))-set(gap),set(range(i+1,6))-set(gap)
survivors=0
for path in product(*(domain(i) for i in range(5))):
    B,C=zip(*path)
    for i,d,j in combinations(range(5),3):
        V=set().union(*C[i:d])
        W=set().union(*B[d+1:j+1])
        if V&W and V&C[j] and W&B[i]:break
    else:
        survivors+=1
        assert B[2]=={1,2} and C[2]=={3,4}
        assert not B[0]&B[2] and not C[2]&C[4]
        assert B[0]&B[1]=={0} and C[3]&C[4]=={5}
print(survivors,'marked projections, all with the forced middle column .BBCC.')
assert survivors==520
