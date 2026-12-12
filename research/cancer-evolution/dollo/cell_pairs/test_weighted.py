from random import Random
from test_recognize import trees
from weighted import build,optimize

def run(n,number):
    X=(1<<n)-1
    rng=Random(n+3684)
    viable=edges=forced=0
    for _ in range(number):
        T=rng.choice(trees(X))
        pool=[g^b for g in T for b in T+(0,) if b&g==b and g!=b]
        F=rng.choices(pool,k=rng.randint(2,9))
        if rng.randrange(3)==0:F.append(rng.randint(1,X))
        G=build(n,F)
        scenarios=[[[rng.randrange(10**8) for i in range(n)] for s in F],
                   [[rng.randrange(2) for i in range(n)] for s in F],
                   [[1]*n for s in F]]
        best=[None]*len(scenarios)
        for t in trees(X):
            B=[]
            for s in F:
                g=min((a for a in t if a&s==s),key=int.bit_count)
                b=g^s
                if b and b not in t:break
                B.append(b)
            else:
                for q,W in enumerate(scenarios):
                    price=sum(W[j][i] for j,b in enumerate(B) for i in range(n) if b>>i&1)
                    if best[q] is None or price<best[q]:best[q]=price
        if best[0] is None:
            assert G is None
            continue
        viable+=1
        edges+=sum(a.bit_count() for a in G[2])//2
        forced+=len(G[0])
        for W,expected in zip(scenarios,best):
            price,_=optimize(n,F,G,lambda j,i:W[j][i])
            assert price==expected,(n,F,G,W,expected,price)
    print(n,number,viable,edges,forced,flush=True)

if __name__=='__main__':
    print('rows cases feasible edges forced')
    for n in range(3,8):run(n,100)
