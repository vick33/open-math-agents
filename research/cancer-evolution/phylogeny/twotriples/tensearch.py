"""Filter by exact displays after row deletion using compatible full split extensions."""
from itertools import combinations
from mixed import Case,Solver,monotonic
from unique import distinct
from tree_mixed import count

def retain(g,omit):
    V=g.V
    I=[r for r in range(-1,g.N-1) if r!=omit]
    # The ordinary splits and three terminal cuts. Require at least two terminal cuts.
    choices=[V.id(('term',omit,v)) for v in range(3)]
    g.atleast(choices,2)
    active=[g.true]*5+choices
    bits=[]
    for i in range(8):
        col=i if i<5 else 5
        a=g.w[col][0 if i<5 else i-5]
        row=[]
        for r in I:
            v=V.id(('cut',omit,i,r))
            row.append(v)
            for u in g.w[col]:g.add(-g.L(u,r),v if a==u else -v)
        bits.append(row)
    for i,j in combinations(range(8),2):
        corners=[]
        for x,y in [(1,1),(1,-1),(-1,1),(-1,-1)]:
            v=V.id(('empty',omit,i,j,x,y))
            corners.append(v)
            for a,b in zip(bits[i],bits[j]):g.add(-v,-a*x,-b*y)
        g.add(-active[i],-active[j],*corners)
def solve(n,name):
    g=distinct(Case(n))
    for r in range(-1,n-1):retain(g,r)
    t=monotonic()
    with Solver(name=name,bootstrap_with=g.cnf) as s:
        val=s.solve()
        print(n,name,len(g.cnf),val,round(monotonic()-t,2),flush=True)
        if val:
            pos=set(s.get_model())
            rows=[''.join(next((str(k) for k,v in enumerate(z) if g.L(v,r) in pos),'.') for z in g.w) for r in range(n-1)]+['0000.0']
            print(rows,flush=True)
            a=count(rows)
            b=[count(rows[:i]+rows[i+1:])[0] for i in range(n)]
            print(a,b,flush=True)
            assert not a[0] and min(a[1:]+b)>0
if __name__=='__main__':
    import sys
    for v in sys.argv[2:]:solve(int(v),sys.argv[1])

