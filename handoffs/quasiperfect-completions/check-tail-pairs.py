import importlib.util,itertools,math,json
from pathlib import Path
w=Path(__file__).parent
def read(name,attr):
    s=importlib.util.spec_from_file_location(name,w/(name+".py"));m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return getattr(m,attr)
tails=read("beauty-tail-pairs","tail_pairs")
fixtures=0;solutions=0
for A,B,C,D in itertools.product(range(1,6),range(1,7),range(1,7),range(-5,8)):
    K=B*C-A*D
    if K<=0:continue
    expected=[(x,y) for x in range(1,(K+C)//A+1) for y in range(1,(K+B)//A+1) if A*x>C and A*y>B and A*x*y-B*x-C*y+D==0]
    assert sorted(tails(A,B,C,D))==expected,(A,B,C,D)
    fixtures+=1;solutions+=len(expected)
def sigma(n):return sum(i for i in range(1,n+1) if n%i==0)
primes=[3,5,7,11,13,17,19];examined=positive_pairs=0;completions=[]
for m in range(1,81):
    s=sigma(m)
    for p,q in itertools.combinations(primes,2):
        if math.gcd(m,p*q)>1:continue
        d=(p-1)*(q-1);A=s*p*q-2*m*d
        if A<=0:continue
        examined+=1
        for x,y in tails(A,s*p,s*q,s-d):
            positive_pairs+=1
            X,Y=x,y
            while X%p==0:X//=p
            while Y%q==0:Y//=q
            if X==Y==1 and x>=p and y>=q:completions.append((m,p,q,x,y))
print(json.dumps(dict(bilinear_fixtures=fixtures,positive_fixture_solutions=solutions,quasiperfect_parameter_triples=examined,admissible_integer_pairs=positive_pairs,quasiperfect_completions=completions)))
