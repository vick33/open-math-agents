"""Direct block products for the base-5 unit of stripped factorials."""
import math,random,json,sys
from pathlib import Path
from array import array
root=Path(__file__).parent
kind=sys.argv[1]
def v5(n):
    v=0
    while n:
        n//=5
        v+=n
    return v
def make(k):
    mod=5**k
    if kind=="gaston":
        pre=array("I",[1])
        for i in range(1,mod):pre.append(pre[-1]*(i if i%5 else 1)%mod)
        assert pre[-1]==mod-1
        def unit(n):
            x=n;u=1;e=0
            while x:
                cycles,r=divmod(x,mod)
                u=(u*pre[r])%mod
                if cycles&1:u=-u
                x//=5
                e+=x
            return u*pow(2,-e,mod)%mod
        return unit
    chunks=array("I",[1])
    for j in range(1,mod//5+1):
        a=5*j-4
        chunks.append(chunks[-1]*a*(a+1)*(a+2)*(a+3)%mod)
    assert chunks[-1]==mod-1
    def unit(n):
        partial=1
        e=(n-sum_digits(n))//4
        while n:
            q,r=divmod(n%mod,5)
            partial=partial*chunks[q]%mod
            for i in range(1,r+1):partial=partial*(5*q+i)%mod
            if (n//mod)&1:partial=(-partial)%mod
            n//=5
        return (partial*pow(pow(2,e,mod),-1,mod))%mod
    return unit
def sum_digits(n):
    s=0
    while n:
        n,r=divmod(n,5);s+=r
    return s
def samples():
    rng=random.Random(137582)
    rows=[]
    for k in range(2,9):
        unit=make(k);M=5**k
        exact=1
        for n in range(1,750):
            exact*=n
            direct=exact//10**v5(n)
            assert unit(n)==direct%M
        found=[]
        for trial in range(128):
            width=rng.randint(60,200); choices=list(range(3,width-k,4))
            i=rng.choice([x for x in choices if x>=k])
            digits=[rng.randrange(5) for _ in range(width)]
            digits[-1]=rng.randrange(1,5)
            for j in range(i-k+1,i+k):digits[j]=0
            n=sum(x*5**j for j,x in enumerate(digits))
            u=unit(n)
            step=unit(5**i)
            val=unit(n+5**i)
            assert val==u*step%M
            assert step%25==13
            assert pow(step,4*5**(k-1),M)==1 and pow(step,2*5**(k-1),M)!=1 and pow(step,4*5**(k-2),M)!=1
            found.append([i,u,step,val])
        rows.append(dict(k=k,examples=found))
    (root/("factorial-unit-switch-"+kind+".json")).write_text(json.dumps(rows,separators=(",",":")))
    print(sum(len(row["examples"]) for row in rows),"large switch checks and",7*749,"small exact checks")
if __name__=="__main__":samples()
