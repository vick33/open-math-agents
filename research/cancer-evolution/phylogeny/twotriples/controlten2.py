"""Generate and independently verify a control with a sole gap on the selected low column."""
from indten import lowroot,verify,Case,distinct,retain,Solver
from time import monotonic
def run(n):
    g=distinct(Case(n))
    for k in range(-1,n-1):retain(g,k)
    for t in range(n-2):g.lex(*[[g.L(v,r) for v in range(13)] for r in (t,t+1)])
    with Solver(name='cadical195',bootstrap_with=g.cnf) as s:
        then=monotonic()
        result=s.solve()
        print('n',n,'sat',result,'seconds',round(monotonic()-then,3),flush=True)
        if not result:return False
        pos=set(s.get_model())
        rows=[''.join(next((str(k) for k,v in enumerate(z) if g.L(v,r) in pos),'.') for z in g.w) for r in range(n-1)]+['0000.0']
        a=verify(rows)
        b=[verify(rows[:i]+rows[i+1:])[0] for i in range(len(rows))]
        print(rows,a,b,flush=True)
        assert not a[0] and min(a[1:]+b)>0
        lowroot(rows,n-1)
        return True
if __name__=='__main__':
    for n in (7,8,9):
        if run(n):break
