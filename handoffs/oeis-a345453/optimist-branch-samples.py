from pathlib import Path
from ctypes import CDLL,POINTER,c_int
import importlib.util,itertools,random,sys,json
d=Path(__file__).parent
sp=importlib.util.spec_from_file_location("offsets",d/"beauty-circular-offsets-retry.py");mod=importlib.util.module_from_spec(sp);sp.loader.exec_module(mod)
offs=mod.circular_offsets
for N in range(2,7):
    for size in range(1,N+1):
        vv=tuple(range(size))
        for jj in itertools.permutations(range(N),size):
            rotated=tuple(sorted(jj));valid=any(jj==rotated[a:]+rotated[:a] for a in range(size))
            try: b,e,f=offs(jj,vv,N)
            except ValueError: assert not valid
            else:
                assert valid and all(0<=x<=N-size for x in e+f)
for J,V in (([0,0],[0,1]),([0,1],[1,1]),([1,0],[2,1]),([0,1],[0,4]),([],[1])):
    try:offs(J,V,4)
    except ValueError:pass
    else:raise AssertionError((J,V))
lib=CDLL(sys.argv[1]).list_pivots
lib.argtypes=[POINTER(c_int),c_int,POINTER(c_int)];lib.restype=c_int
def legal(p):
    n=len(p);out=(c_int*n)();m=lib((c_int*n)(*p),n,out);return list(out[:m])
def ext(q,a):
    p=[v+(v>=a) for v in q];p.insert(a,a);return p[a:]+p[:a]
rng=random.Random(30112026)
results=[]
for start in (50,102,254,502):
    q=[5,7,4,2,0,9,3,6,1,8]
    while len(q)<start:
        n=len(q);r=(n-10)%4;q=ext(q,(2,n-2,n-1,3)[r])
    orig=q[:];D={i-v for i,v in enumerate(q)};assert len(D)<=18
    min_fraction=1
    for sample in range(16):
        p=orig[:];ix=list(range(start));vv=list(range(start))
        for r in range(40):
            N=len(p);b,e,f=offs(ix,vv,N);assert min(e+f)>=0 and max(e+f)<=r
            assert all(p[ix[i]]==vv[v] for i,v in enumerate(orig))
            eps={ (d+b+z)%N for d in D for z in range(-r,r+1) }
            residues={(i-v)%N for i,v in enumerate(p)};assert len(residues-eps)<=r
            choices=legal(p);assert N-len(choices)<=6*(len(D)*(2*r+1)+r)
            if r in (0,15,39):assert choices==[a for a in range(1,N+1) if all(i!=v for i,v in enumerate(ext(p,a)))]
            min_fraction=min(min_fraction,len(choices)/N);a=rng.choice(choices)
            ix=[i+(N+1-a) if i<a else i+1-a for i in ix];vv=[v+(v>=a) for v in vv]
            p=ext(p,a)
    results.append(dict(start=start,offsets=len(D),sampled_steps=640,min_legal_fraction=min_fraction))
print(json.dumps(results))
