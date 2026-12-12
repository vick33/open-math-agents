from mixed import Case, Solver, monotonic
from concurrent.futures import ProcessPoolExecutor
def run(solver):
    g=Case(14)
    # Name any anchored binary as a complete balanced split.
    g.add(*[g.conj(*[-u for u in g.gap[i]]) for i in range(4)])
    from pysat.card import CardEnc
    for i in range(4):
        for v in g.w[i]:
            for c in CardEnc.atleast([g.L(v,r) for r in range(-1,13)],7,vpool=g.V).clauses:
                g.add(*g.gap[i],*c)
    # Each row has exactly one gap. For x implicit only J has a gap.
    for r in range(13):g.atmost([g.gap[i][r] for i in range(6)],1)
    t=monotonic()
    with Solver(name=solver,bootstrap_with=g.cnf) as s:
        val=s.solve()
        ans=[solver,val,round(monotonic()-t,2)]
        if val:
            pos=set(s.get_model())
            ans.append([''.join(next((str(k) for k,v in enumerate(z) if g.L(v,r) in pos),'.') for z in g.w) for r in range(13)]+['0000.0'])
        print(*ans,flush=True)
if __name__=='__main__':
    with ProcessPoolExecutor(2) as ex:list(ex.map(run,['cadical195','kissat404']))
