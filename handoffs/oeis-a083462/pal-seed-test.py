from pathlib import Path
import runpy, random, json
from time import perf_counter
root=Path(__file__).parent
sample=runpy.run_path(str(root/"beauty-power-enclosure.py"))["scaled_power"]
def direct(e,d):
    l=u=1;s=0
    for bit in bin(e)[2:]:
        factor=2 if bit=="1" else 1
        l=l*l*factor;u=u*u*factor;s+=s
        cut=max(0,len(str(u))-d)
        if cut:
            v=10**cut;l//=v;u=-(-u//v);s+=cut
    return l,u,s
def contains(a,b):
    l,u,s=a;x,y,t=b
    if s>=t:
        return l*10**(s-t)<=x and y<=u*10**(s-t)
    return l<=x*10**(t-s) and y*10**(t-s)<=u
rng=random.Random(835462)
exact=0;large=0
for digits in (25,34,60,100):
    for e in [0,1,2,63,127,128,255,512]+[rng.randint(0,10000) for _ in range(220)]:
        l,u,s=sample(e,digits)
        assert 1<=l<=u<10**digits and s>=0 and l*10**s<=2**e<=u*10**s,(e,digits)
        exact+=1
    for e in [10**15,10**12,10**10]+[rng.randrange(10**15) for _ in range(140)]:
        a=sample(e,digits)
        assert 1<=a[0]<=a[1]<10**digits and contains(a,direct(e,digits+50)),(e,digits,a)
        large+=1
print(json.dumps(dict(exact=exact, high_precision=large)))
