"""Exact fair-word checks and a small independent prime census for the decimal wedge."""
from collections import defaultdict, Counter
from itertools import product
from math import comb,isqrt

def allowed(tag,x,y):
    if x < 0: return False
    if tag == 'sqrt2': return y*y <= 2*x*x
    a,b=tag
    return b*abs(y)<=a*x

directions=((0,0,6),(1,0,1),(-1,0,1),(0,1,1),(0,-1,1))
digits=[(0,0),(1,0),(-1,0),(0,1),(0,-1)]+[(0,0)]*5

def evolve(states,test):
    out=defaultdict(int)
    for (x,y),w in states.items():
        for dx,dy,c in directions:
            z=(x+dx,y+dy)
            if test(*z): out[z]+=c*w
    return out

def passes(word,tag):
    x=y=0
    for d in word:
        dx,dy=digits[d];x+=dx;y+=dy
        if not allowed(tag,x,y): return False
    return True

def prime_sieve(stop):
    flags=bytearray(b'\x01')*(stop+1); flags[:2]=b'\0\0'
    for i in range(2,isqrt(stop)+1):
        if flags[i]:
            length=(stop-i*i)//i+1
            flags[i*i::i]=b'\0'*length
    return (i for i in range(2,stop+1) if flags[i])

def main():
    tags=[(1,2),(1,1),(2,1),'sqrt2']; nmax=150
    for tag in tags:
        origin={(0,0):1};east={(1,0):1}
        strict={(1,0):1};F=[1];g=[1];h=[0,6];u=[1]
        for n in range(1,nmax+1):
            test=lambda x,y:allowed(tag,x,y)
            if tag=='sqrt2':
                g.append(sum(strict.values()))
                h.append(strict.get((1,0),0))
                u.append(sum(h[i]*u[n-i] for i in range(1,n+1)))
                strict=evolve(strict,lambda x,y:x>0 and y*y<2*x*x)
            previous=F[-1];U=2*previous+sum(east.values())
            origin=evolve(origin,test); east=evolve(east,test)
            F.append(sum(origin.values()))
            assert U==F[-1]-4*previous
            if tag=='sqrt2': assert F[-1]==sum(u[j]*g[n-j] for j in range(n+1))
            if tag==(1,1):
                assert F[-1]==sum(comb(n,j)*6**(n-j)*comb(j,j//2)**2 for j in range(n+1))
            if n<=4:
                words=product(range(10),repeat=n)
                valid=units=0
                for word in words:
                    if passes(word,tag): valid+=1;units+=(word[0] in (1,3,7,9))
                assert (valid,units)==(F[-1],U)
        print('word checks',tag,'lengths',nmax,'final',F[-1], 'unit/fair ratio', (2.5* (F[-1]-4*F[-2])/10**nmax)/(F[-1]/10**nmax))
    counts={tag:Counter() for tag in tags};nextcheck=10; order=[1,3,7,9,2,5]
    for p in list(prime_sieve(10**6))+[10**6+1]:
        while p>nextcheck:
            for tag in tags:print('prime',nextcheck,tag,[counts[tag][u] for u in order])
            nextcheck*=10
        if p>10**6:break
        word=[int(d) for d in str(p)[::-1]]
        for tag in tags:
            if passes(word,tag):counts[tag][p%10]+=1
    print('all assertions passed')
if __name__=='__main__':main()
