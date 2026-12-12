"""Find a certified derivative sign crossing, without claiming global uniqueness."""
import endpoints as ep
from fractions import Fraction as F

def locate(n,guess):
    data=ep.system(n)
    cache={}
    def at(j):
        if j not in cache:
            cache[j]=ep.test(n,data,j)
        sign,gap,err=cache[j]
        return sign*gap
    a,b=guess-100,guess+100
    for _ in range(10):
        y,z=at(a),at(b)
        x=F(a*z-b*y,z-y)
        j=x.numerator//x.denominator
        assert 0<j<ep.Q
        if at(j)>0 and at(j+1)<0:
            return j,min(cache[t][1]//cache[t][2] for t in (j,j+1))
        a,b=j,j+1
    raise ArithmeticError
if __name__=='__main__':
    p,q=4488158,4490747
    for n in range(33,65):
        j,ratio=locate(n,2*q-p)
        assert j>q+1
        print(2*n+2,j,ratio,flush=True)
        p,q=q,j
