from shrink import *
from shrink import choices as disjoint
def choices(s,q):
    # For 6 or more cells, fix a spanning forest of the matchings
    # among size-two cells. Retain all other block realizations.
    if len(s)<6:return disjoint(s,q)
    groups=list(range(len(s)))
    out=[]
    for i,a in enumerate(s):
        for j in range(i+1):
            b=s[j]
            opts=block(a,b,q[i][j],q[j][i],i==j)
            if a==b==2 and q[i][j]==1 and groups[i]!=groups[j]:
                opts=opts[:1]
                g,h=groups[i],groups[j]
                groups=[g if t==h else t for t in groups]
            out.append((sum(s[:i]),sum(s[:j]),opts))
    return out
