"""vick33 independent check of woud420-10. Run with python-flint 0.9.0 after exporting the four JSONs."""
import json
from pathlib import Path
from math import prod
from flint import fmpz_mat, fmpz_poly as poly, fmpz_mpoly_ctx, fmpz_mod_poly_ctx

def read(name): return json.loads(Path(name+'.json').read_text())
def generator(rates,group=lambda x:x):
    n=len(rates)
    full=(1<<n)-1
    reps={group(i):i for i in range(1,full)}
    size=len(reps)
    idx={g:i for i,g in enumerate(reps)}
    matrices=[fmpz_mat(size+1,size+1) for _ in range(2)]
    for i,mask in enumerate(reps.values()):
        for j in range(n):
            receiving=mask>>j&1
            inflow=sum(rates[k][j] for k in range(n) if (mask>>k&1)!=receiving)
            new=mask^(1<<j)
            M=matrices[1-receiving]
            M[i,i]+=inflow
            if new:
                dest=size if new==full else idx[group(new)]
                M[i,dest]-=inflow
    for j in range(n): matrices[0][size,idx[group(1<<j)]]+=1
    def dets(r):
        M=matrices[0]+matrices[1]*r
        block=fmpz_mat([a[:-1] for a in M.tolist()[:-1]])
        return M.det(),block.det()
    return dets

six=read('six')
p,q,h=map(lambda k:poly(six[k]),('numerator','denominator','quotient'))
X=poly([0,1])
assert q*X**5-sum(X**i for i in range(6))*p==X**5*(X-1)**2*h
assert min(q.coeffs())>0 and min(h.coeffs())==1247492987356918579200
w=[[0 if i==j else (8,4,1)[i//3+j//3] for j in range(6)] for i in range(6)]
dets=generator([[v*(28//sum(a)) for v in a] for a in w])
assert max(p.degree(),q.degree())<=14
# Cross difference has degree <= 62+14=76.
for r in range(1,78):
    J,L=dets(r)
    assert J*q(r)==6*L*p(r) and L>0
print("Full labelled 62-state process matches at 77 points, hence identically. Positive gap coefficients:",h.degree()+1)

curve=list(map(poly,read('curve')))
def grouped(mask): return ((mask&7).bit_count(),(mask>>3).bit_count())
for x in range(29,58):
    t=x+20
    D=18*(40000+t*t)-2200*t
    U=200*(27*t-400)
    V=D-t*(27*t-400)
    M=[[0 if i==j else [[3*(D-U),2*U],[2*V,3*(D-V)]][i//3][j//3] for j in range(6)] for i in range(6)]
    dets=generator(M,grouped)
    K=167176883404800000*(9*x*x-740*x+341600)*((x-180)*(27*x+140)*(x+420)*(9*x*x+7560*x-652400))**2
    for r in range(2,22):
        J,L=dets(r)
        assert 6*r**5*L-sum(r**i for i in range(6))*J==r**5*(r-1)**2*K*sum(a(x)*r**i for i,a in enumerate(curve))
print('Gap identity on independent grid 29 x 20 (bidegree <= 28,19)')
A,f,g=read('degrees')
C=fmpz_mpoly_ctx.get(('s','r'))
s,r=C.gens()
a=sum(v*s**i*r**j for j,row in enumerate(A) for i,v in enumerate(row))
der=a.derivative(1)
u=-9*X**2+3240*X+708400
v=54*X**2-4440*X+2049600
for row,z in zip(A,curve):
    assert 15625*6**7*z==5184*sum(co*u**i*v**(7-i) for i,co in enumerate(row))
for j,target in enumerate((f,g)):
    R=a.resultant(der,1-j)
    T=poly([0])
    for key,c in R.to_dict().items(): T+=c*X**key[j]
    q,remainder=divmod(T,poly(target))
    assert not remainder and q.degree()==(14 if j==0 else 7)
    assert fmpz_mod_poly_ctx(157)(target).is_irreducible()
    print('Eliminated',('r','s')[j], 'degree',T.degree(),'irreducible degree-119 factor, residual',q//q.content())
assert poly(f).resultant(poly([4,12,-47]))%11==7
print('Non-square norm obstruction mod 11 verified')
four=read('four')
assert fmpz_mod_poly_ctx(19)(four['irreducible']).is_irreducible()
for z in range(107,136):
    w=[[0,1000,601,602],[1000,0,603,605],[601,603,0,z],[602,605,z,0]]
    scale=prod(map(sum,w))
    dets=generator([[e*(scale//sum(a)) for e in a] for a in w])
    for r in range(2,17):
        J,L=dets(r)
        assert J==sum(poly(row)(z)*r**i for i,row in enumerate(four['J']))
        assert L==sum(poly(row)(z)*r**i for i,row in enumerate(four['L']))
print('K4 determinant identities on 29 x 15 independent grid, degree-14 factor irreducible')
