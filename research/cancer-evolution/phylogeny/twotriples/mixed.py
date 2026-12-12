"""One three-block column, five partial splits, unique gap outside fixed low split."""
from unique import Mixed,profiles
from pysat.formula import IDPool
from pysat.solvers import Solver
from itertools import product,combinations
from time import monotonic
class Case(Mixed):
    def __init__(self,n,covered=True):
        self.V=IDPool()
        self.cnf=[]
        self.connected={}
        self.true=self.V.id('T')
        self.add(self.true)
        self.w=[(2*i,2*i+1) for i in range(5)]+[(10,11,12)]
        self.col=[i for i,z in enumerate(self.w) for v in z]
        self.prof=profiles(6,[3],1,[0])
        self.N=n
        I=range(n-1)
        L=self.L
        gap=[]
        for i,z in enumerate(self.w):
            g=[]
            for t in I:
                a=[L(v,t) for v in z]
                self.atmost(a,1)
                g.append(self.conj(*[-b for b in a]))
            gap.append(g)
            self.atmost(g,5-len(z)-int(i==4))
            for v in z:self.atleast([L(v,t) for t in I],2-int(i!=4 and v==z[0]))
        if covered:
            for t in I:self.add(*[g[t] for g in gap])
        self.gap=gap
        # A low ordinary split among the first four.
        self.add(*[self.conj(*[self.disj(*[-u for u in triple]) for triple in combinations(gap[i],3)]) for i in range(4)])
        for i,j in combinations(range(13),2):
            if self.col[i]==self.col[j]:continue
            val=self.disj(*[self.conj(L(i,t),L(j,t)) for t in range(-1,n-1)])
            self.add(-self.g(i,j),val)
            self.add(self.g(i,j),-val)
        # a = orientation at 4 plus twice the order bit at 5.
        mode=[[self.V.id(('mode',i,a)) for a in range(4)] for i in range(4)]
        for row in mode:
            self.add(*row)
            self.atmost(row,1)
        for t in range(n-2):
            self.lex(*[[L(v,r) for i in (4,5,0,1,2,3) for v in self.w[i]] for r in (t,t+1)])
        for i in range(3):
            for a in range(4):
                for b in range(a):self.add(-mode[i][a],-mode[i+1][b])
                self.lex(*[[L(v,r) for r in I for v in self.w[j]] for j in (i,i+1)],self.conj(mode[i][a],mode[i+1][a]))
        for a in range(4):
            j=8+(a&1)
            first,last=(11,12) if a<2 else (12,11)
            nodes=[1,3,5,7,j,first,last]
            choices=[]
            for length in range(2,8):
                for U in combinations(nodes,length):
                    contacts=[]
                    for v in U:
                        earlier=[10] if v>=11 else [v^1]
                        if v==last:earlier.append(first)
                        contacts.append(self.disj(*[self.g(s,w) for s in earlier for w in U if w!=v]))
                    bad=self.conj(self.conn(sum(1<<v for v in U)),*contacts)
                    choices.append(bad)
                    if (a<2 and j not in U) or (a%2==0 and first not in U and last not in U):
                        self.add(-bad)
                    for i in range(4):
                        if nodes[i] not in U:self.add(-mode[i][a],-bad)
            self.add(*choices)
def run(job):
    n,solver=job
    g=Case(n)
    t=monotonic()
    with Solver(name=solver,bootstrap_with=g.cnf) as s:
        val=s.solve()
        ans=[n,solver,val,round(monotonic()-t,2)]
        if val:
            pos=set(s.get_model())
            ans.append([''.join(next((str(k) for k,v in enumerate(z) if g.L(v,r) in pos),'.') for z in g.w) for r in range(n-1)]+['0000.0'])
        print(*ans,flush=True)
if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(4) as ex:list(ex.map(run,product(range(11,17),('cadical195','kissat404'))))
