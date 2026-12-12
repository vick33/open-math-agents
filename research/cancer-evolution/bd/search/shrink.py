from graphs import *
@cache
def reduced(a,b,r,s,same):
    opts=block(a,b,r,s,same)
    kept=[]
    for edges in opts:
        row=[0]*a
        col=[0]*b
        for i,j in edges:
            row[i]|=1<<j
            col[j]|=1<<i
            if same:row[j]|=1<<i
        if same:
            row=[int(format(x,"0%db"%a)[::-1],2) for x in row]
            if any(row[i]&~(1<<(a-1-j))>row[j]&~(1<<(a-1-i)) for i in range(a) for j in range(i+1,a)):
                continue
        else:
            if row!=sorted(row) or col!=sorted(col):continue
        kept.append(edges)
    assert kept
    return tuple(kept)

def choices(s,q):
    blocks=[]
    for i,a in enumerate(s):
        for j in range(i+1):
            b=s[j]
            args=a,b,q[i][j],q[j][i],i==j
            orig=block(*args)
            few=reduced(*args)
            blocks.append((len(orig)/len(few),i,j,orig,few))
    used=set()
    out=[]
    for ratio,i,j,orig,few in sorted(blocks,reverse=True):
        if i not in used and j not in used:
            used.update((i,j))
            opts=few
        else:opts=orig
        out.append((sum(s[:i]),sum(s[:j]),opts))
    return out

if __name__=='__main__':
    c=Counter()
    for line in sys.stdin:
        s,q,r=json.loads(line)
        c[tuple(s)]+=prod(len(z) for i,j,z in choices(s,q))
    print(sum(c.values()),c)
