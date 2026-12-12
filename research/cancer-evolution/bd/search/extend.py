from forest import *
c=Counter()
for line in sys.stdin:
    s,q,r=json.loads(line)
    parts=[]
    for I,J,opts in choices(s,q):
        parts.append([sum(1<<(max(I+i,J+j)*(max(I+i,J+j)-1)//2+min(I+i,J+j)) for i,j in pairs) for pairs in opts])
    for seq in product(*parts):
        print(sum(seq))
        c[len(s)]+=1
print(c,file=sys.stderr)
