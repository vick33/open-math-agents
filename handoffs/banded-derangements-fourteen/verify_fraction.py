"""Recheck the transfer certificate with FLINT using only the two supplied vectors."""
import gzip
import json
import sys
from pathlib import Path
from math import comb, isqrt

from flint import nmod_poly

def read_vector(path):
    opener = gzip.open if path.suffix==".gz" else open
    with opener(path,"rt",encoding="ascii") as stream:
        return [int(line) for line in stream]

def verify(width, count_path, denominator_path):
    p=65521
    assert all(p%d for d in range(2,isqrt(p)+1))
    bound=(comb(2*width,width)+2**width)//2
    terms=read_vector(count_path)
    coefficients=read_vector(denominator_path)
    assert len(terms)>=2*bound and len(coefficients)==bound+1
    assert all(0<=a<p for a in terms) and all(0<=a<p for a in coefficients)
    q=nmod_poly(coefficients,p)
    assert q.degree()==bound and int(q[0])==1
    product=(q*nmod_poly(terms,p)).truncate(len(terms))
    assert product.degree()<bound
    assert q.gcd(product)==nmod_poly([1],p)
    print(json.dumps({"prime":p,"width":width,"terms":len(terms),"degree_bound":bound,"numerator_degree":product.degree(),"denominator_degree":q.degree(),"top_denominator_coefficient":int(q[q.degree()]),"coprime":True},sort_keys=True))

if __name__=="__main__":
    verify(int(sys.argv[1]),Path(sys.argv[2]),Path(sys.argv[3]))
