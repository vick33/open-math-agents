import quotient
from math import lcm
quotient.M=27720
quotient.D=lcm(*(2*a*b-a-b for a in range(1,12) for b in range(1,12) if a*b>1))
from quotient import matrices,score
from collections import Counter
import os,subprocess
from functools import cache

@cache
def regular(n,r):
    cmd=[os.getenv('GENG','nauty-geng'),'-q',f'-d{r}',f'-D{r}',str(n)]
    lines=subprocess.check_output(cmd).splitlines()
    out=[]
    for line in lines:
        assert line[0]==63+n
        bits=''.join(format(x-63,'06b') for x in line[1:])
        adj=[0]*n
        for bit,(i,j) in zip(bits,((i,j) for i in range(n) for j in range(i))):
            if bit=='1':
                adj[i]|=1<<j
                adj[j]|=1<<i
        assert all(x.bit_count()==r for x in adj)
        out.append(adj)
    return out

@cache
def count(a,cap,r):
    if a==0:return int(not any(cap))
    from itertools import combinations
    return sum(count(a-1,tuple(v-(i in js) for i,v in enumerate(cap)),r) for js in combinations([i for i,v in enumerate(cap) if v],r))
def cases():
    for a in range(1,7):
        s=(a,12-a)
        for q,d in matrices(s):

            if score(s,q,d)>=0:
                yield a,12-a,q[0][0],q[1][1],q[0][1],q[1][0]

if __name__=='__main__':
    hist=Counter()
    for a,b,x,y,k,l in cases():
        hist[a,k]+=len(regular(a,x))*len(regular(b,y))*count(a,(l,)*b,k)
    print(sum(hist.values()),hist)
