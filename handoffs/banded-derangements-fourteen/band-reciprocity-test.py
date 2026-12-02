"""Test the inverse-transfer formula independently of the direct permanent DP."""
from itertools import combinations,permutations
from math import comb
from pathlib import Path
import random,runpy
root=Path(__file__).parent
perm=runpy.run_path(str(root/"gaston-permanent-subset.py"))["perm_subset"]
inverse=runpy.run_path(str(root/"beauty-modular-inverse.py"))["invert_prime"]
def transfer(p,q,t,mod):
    w=p+q
    states=sorted(sum(1<<j for j in c) for c in combinations(range(w),p))
    rank={s:i for i,s in enumerate(states)}
    matrix=[[0]*len(states) for s in states]
    for i,s in enumerate(states):
        for j,c in enumerate(t):
            if (s>>j)&1:continue
            filled=s|(1<<j)
            if filled&1:matrix[i][rank[filled>>1]]=c%mod
    return matrix,states,rank
def brute(n,p,q,t,mod):
    answer=0
    for pi in permutations(range(n)):
        weight=1
        for i,j in enumerate(pi):
            index=j-i+p
            if not 0<=index<=p+q:weight=0;break
            weight=weight*t[index]%mod
        answer=(answer+weight)%mod
    return answer
def moments(mat,i,N,mod):
    v=[int(j==i) for j in range(len(mat))]
    out=[]
    for n in range(N+1):
        out.append(v[i])
        v=[sum(x*y for x,y in zip(row,v))%mod for row in mat]
    return out
rng=random.Random(137714)
assert inverse([[0,1],[1,-1]],5)==[[1,1],[1,0]]
assert inverse([[2,1],[4,2]],5) is None
cases=0;perms=0;matrix_entries=0
for mod in (2,3,7,101):
    for p in (1,2,3):
        for q in (1,2,3):
            for t in (list(range(1,p+q+2)),[rng.randrange(-7,8) for _ in range(p+q+1)],[1]+[0]*(p+q-1)+[1]):
                t[0]=rng.randrange(1,mod);t[-1]=rng.randrange(1,mod)
                l,r=t[0],t[-1];scale=pow(l*r,-1,mod)
                dual=[pow(l,-1,mod)]+[-scale*c%mod for c in t[-2:0:-1]]+[pow(r,-1,mod)]
                T,states,rank=transfer(p,q,t,mod);D,_,_=transfer(p,q,dual,mod)
                copied=[row.copy() for row in T];inv=inverse(T,mod);assert T==copied and inv is not None
                W=p+q;idx=rank[(1<<p)-1]
                rev=[rank[int(f"{s:0{W}b}"[::-1],2)] for s in states]
                size=len(T)
                for i in range(size):
                    for j in range(size):
                        assert inv[i][j]==D[rev[i]][rev[j]]
                        assert sum(a*inv[k][j] for k,a in enumerate(T[i]))%mod==int(i==j)
                        assert sum(a*T[k][j] for k,a in enumerate(inv[i]))%mod==int(i==j)
                matrix_entries+=size**2
                neg=moments(inv,idx,W+8,mod);pos=moments(T,idx,8,mod)
                assert neg[1:W]==[0]*(W-1)
                pref=pow(l,-q,mod)*pow(r,-p,mod)%mod
                for n in range(9):
                    direct=perm(n,p,q,t,mod)
                    other=perm(n,p,q,dual,mod)
                    if n<=5:assert direct==brute(n,p,q,t,mod) and other==brute(n,p,q,dual,mod)
                    assert direct==pos[n] and neg[W+n]==pref*other%mod
                    perms+=2
                cases+=1
print(f"{cases} weighted bands, {matrix_entries} inverse matrix entries, {perms} open permanent values; all identities matched")
