from flint import fmpz_mat, fmpz_poly
from math import factorial,comb,lcm,prod
from fractions import Fraction as Q
from itertools import product

# Construct rows from individual parent-target pairs. Use no holding transitions.
def setup(n,seed=False):
    b=n-2
    if seed:
        w=(Q(6),Q(66),Q(121))
        states=list(range(1,2**n-1))
        project=lambda mask:mask
    else:
        s=2-Q(2,b*(b+1))
        w=(s,Q(1),(s+b-2*s)/((b-1)*s))
        states=[i+3*j for i,j in product(range(3),range(b+1)) if 0<i+j<n]
        project=lambda mask:(mask&3).bit_count()+3*(mask>>2).bit_count()
    row={v:i for i,v in enumerate(states)}
    m=len(states)
    degree=[sum(w[int(i>=2)+int(j>=2)] for j in range(n) if i!=j) for i in range(n)]
    rate=[[w[int(i>=2)+int(j>=2)]/degree[i] for j in range(n)] for i in range(n)]
    scale=lcm(*(q.denominator for line in rate for q in line))
    rate=[[int(q*scale) for q in line] for line in rate]
    A,B=fmpz_mat(m,m),fmpz_mat(m,m)
    h=fmpz_mat(m,1)
    for k,c in enumerate(states):
        mask=c if seed else ((1<<(c%3))-1)+4*((1<<(c//3))-1)
        assert project(mask)==c
        for i,j in product(range(n),repeat=2):
            if (mask>>i^mask>>j)&1:
                to=project(mask^(1<<j))
                mat=B if mask>>i&1 else A
                v=rate[i][j]
                mat[k,k]+=v
                if to in row:mat[k,row[to]]-=v
                elif to:h[k,0]+=v
    source=fmpz_mat(1,m)
    for i in range(n):source[0,row[project(1<<i)]]+=1
    return A,B,h,source

def seed_check():
    P=fmpz_poly([189382299,812408651,1684734470,2131969410,1679318045,811621151,191712774])
    H=[191712774,1003333925,2684487370,4828529680,6493282125]
    D=fmpz_poly(H+[7103042252]+H[::-1])
    C=fmpz_poly([4439,11817,15313,37923,51903,33484,3496])
    X=fmpz_poly([0,1])
    assert D-P*fmpz_poly([1]*5)==525*(X-1)**2*C
    A,B,h,S=setup(5,True)
    points=sorted(set(Q(i,j) for i in range(1,10) for j in range(1,10)))
    for r in points:
        p,q=r.as_integer_ratio()
        f=(q*A+p*B).solve(h*p)
        def homogeneous(g):
            return sum(int(z)*p**i*q**(10-i) for i,z in enumerate(g.coeffs()))
        assert sum(S[0,i]*f[i,0] for i in range(30))*homogeneous(D)==5*homogeneous(P*X**4)
    assert len(points)>40
    print('full K5',len(points),'distinct rational points, cross degree <=40, residual matches',flush=True)

# Form the scaled gap directly with a single modified bordered determinant.
def signs(n):
    A,B,h,S=setup(n)
    m=A.nrows()
    assert m==3*n-5
    def val(r):
        M=fmpz_mat(m+1,m+1)
        T=A+r*B
        for i in range(m):
            for j in range(m):
                M[i,j]=T[i,j]
            M[i,m]=r*h[i,0]
            M[m,i]=S[0,i]*sum(r**k for k in range(n))
        M[m,m]=n*r**(n-1)
        v,d=divmod(M.det(),r**(n-1)*(r-1)**2)
        assert d==0
        return v
    X=fmpz_poly([0,1])
    nodes=list(range(2,m+1))
    F=prod((X-i for i in nodes),start=fmpz_poly([1]))
    curve=fmpz_poly([])
    for i in nodes:
        basis=F//(X-i)
        curve+=basis*(val(i)*(1 if (m-i)%2==0 else -1)*comb(m-2,i-2))
    # degree after factoring r^(n-1)(r-1)^2 is at most m-2, no assumed leading zeros
    assert curve.degree()==m-4 and all(curve[i]>0 for i in range(m-3))
    assert curve(-2)==val(-2)*factorial(m-2)
    print(n,m,curve.degree(),m-3,'positive',flush=True)
if __name__=='__main__':
    seed_check()
    for n in range(5,33): signs(n)

