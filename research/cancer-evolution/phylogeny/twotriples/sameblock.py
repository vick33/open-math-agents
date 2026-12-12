"""Cross-check the final four-split impossibility with a fixed common opposite."""
from splits import Split
from pysat.solvers import Solver
G=Split(4,0,11,False,False,False)
for i in (0,1):
    for r in range(10):
        # Three leaves common to the away sets. Three more are opposite
        # on both splits, along with the implicit eleventh (root) taxon.
        if r<3 or i==0 and 3<=r<5 or i==1 and 8<=r:
            G.add(G.members(i,r))
        elif 5<=r<8:G.add(G.exclusions(i,r))
        else:G.add(G.gap[i][r])
for name in ['cadical195','kissat404','glucose42']:
    with Solver(name=name,bootstrap_with=G.cnf) as s:
        val=s.solve()
        print(name,val)
        assert not val
