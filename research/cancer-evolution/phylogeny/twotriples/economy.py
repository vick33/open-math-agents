"""Enumerate deletion allocations. Label 0 is a largest block on each axis."""
from itertools import product
rows=[x for x in product(range(4),repeat=3) if sum(x)==3]
def possible(a):
    for i,j in product((1,2),repeat=2):
        # Must have a row-specific 2x2 obstruction containing (i,j).
        for i2,j2 in product(range(3),repeat=2):
            if i2==i or j2==j:continue
            if a[i2][j] or a[i2][j2]:continue
            if a[i][j]+a[i][j2]==3 and (i2 or j2):continue
            break
        else:return False
    return True
if __name__=='__main__':
    tables=[a for a in product(rows,repeat=3) if all(sum(c)==3 for c in zip(*a))]
    ok=[a for a in tables if possible(a)]
    print(len(tables),'allocation matrices;',len(ok),'survive')
    assert len(tables)==55 and not ok
