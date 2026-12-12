"""Recognize the twelve-vertex graph from the only surviving graph6 code."""
from pathlib import Path
lines=(Path(__file__).parent/'hits12.g6').read_text().splitlines()
assert len(lines)==1 and lines[0][0]=='K'
bits=''.join(format(ord(x)-63,'06b') for x in lines[0][1:])
assert len(bits)==66
edges={(i,j) for x,(i,j) in zip(bits,((i,j) for j in range(12) for i in range(j))) if x=='1'}
adj=[{i^j^v for i,j in edges if v in (i,j)} for v in range(12)]
permutation=[]
for i,j in sorted(edges):
    if len(adj[i])==len(adj[j])==3:
        permutation.extend([i,*sorted(adj[i]-{j}),j,*sorted(adj[j]-{i})])
assert sorted(permutation)==list(range(12))
def required(i,j):
    return i//3==j//3 or (i%3==j%3==0 and i//6==j//6) or (i%3!=0 and j%3!=0 and i//6!=j//6)
for i in range(12):
    for j in range(i):
        assert required(i,j)==(permutation[i] in adj[permutation[j]])
print('Certificate labels 0..11 map to',permutation)
