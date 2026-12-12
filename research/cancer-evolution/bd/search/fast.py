from quotient import *
def canonical(s):
    k=len(s)
    q=[[0]*k for _ in s]
    pairs=list(combinations(range(k),2))
    opts=[[(r*s[j]//g,r*s[i]//g) for r in range(g+1)]
          for i,j in pairs for g in [gcd(s[i],s[j])]]
    def gen(t):
        if t==len(pairs):
            d=[sum(row) for row in q]
            if min(d)==0 or min(d)==max(d):return
            seen=1
            for _ in s:
                old=seen
                for i,row in enumerate(q):
                    if seen>>i&1:
                        for j,x in enumerate(row):
                            if x:seen|=1<<j
                if old==seen:break
            if seen==(1<<k)-1:
                yield q,d
            return
        i,j=pairs[t]
        low=0
        # Identical diagonal, size and previous rows imply nondecreasing columns.
        if j>i+1 and s[j]==s[j-1] and q[j][j]==q[j-1][j-1] and all(q[h][j]==q[h][j-1] for h in range(i)):
            low=q[i][j-1]
        # Adjacent equal-type rows must be sorted when their shared edge is omitted.
        if i and s[i]==s[i-1] and q[i][i]==q[i-1][i-1] and all(q[i][h]==q[i-1][h] for h in range(j) if h!=i and h!=i-1):
            low=max(low,q[i-1][j])
        for a,b in opts[t]:
            if a>=low:
                q[i][j]=a
                q[j][i]=b
                yield from gen(t+1)
    for diag in product(*(range(0,m,2 if m%2 else 1) for m in s)):
        if any(s[i]==s[i-1] and diag[i]<diag[i-1] for i in range(1,k)):continue
        for i,v in enumerate(diag):q[i][i]=v
        yield from gen(0)
if __name__=='__main__':
    for k in range(int(sys.argv[1]),int(sys.argv[2])+1):
        tot=Counter()
        for s in partitions(k):
            n=0
            for q,d in canonical(s):
                tot['visited']+=1
                r=score(s,q,d)
                if r>=0 and refine(q)==k:
                    print(json.dumps([s,q,r]))
                    n+=1
                    tot['retained']+=1
            print(s,n,tot,file=sys.stderr,flush=True)
