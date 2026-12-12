"""Re-evaluate the 11 changed order-ten decisions using exact rational arithmetic."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
lines=(Path(__file__).parent/'difference.g6').read_text().splitlines()
assert len(set(lines))==11
for line in lines:
    n=ord(line[0])-63
    assert n==10
    bits=''.join(format(ord(x)-63,'06b') for x in line[1:])
    adj=[set() for _ in range(n)]
    for bit,(i,j) in zip(bits,((i,j) for j in range(n) for i in range(j))):
        if bit=='1':
            adj[i].add(j)
            adj[j].add(i)
    u=[F(1,len(a)) for a in adj]
    t=[sum(u[j] for j in a) for a in adj]
    C=-sum(x*x for x in t)
    for i,j in combinations(range(n),2):
        if j in adj[i]:
            C+=(u[i]+u[j])*((t[i]-u[j])*t[j]+(t[j]-u[i])*t[i])/(2-u[i]-u[j])
    assert C<0
    print(line,C/n)
