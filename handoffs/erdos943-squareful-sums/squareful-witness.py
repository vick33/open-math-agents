"""Enumerate the two-squareful witness list at an exact target and write its Lean certificate."""
from math import isqrt
from pathlib import Path
import sys
n=int(sys.argv[1]);root=Path(__file__).parent
terms={0:(0,1)}
b=1
while b**3<=n:
    if all(b%(k*k) for k in range(2,isqrt(b)+1)):
        for a in range(1,isqrt(n//(b**3))+1):
            m=a*a*b**3
            assert m not in terms
            terms[m]=a,b
    b+=1
rows=[(*terms[m],*terms[n-m]) for m in sorted(terms) if n-m in terms]
header=["import PowerfulWitness","namespace OMA.SquarefulSum",f"namespace Witness{n}","open AdditiveCombinatorics","set_option maxHeartbeats 0","set_option maxRecDepth 150000"]
header+=["def rows : List RepWitness := ["+",\n".join(f"⟨{a},{b},{c},{d}⟩" for a,b,c,d in rows)+"]"]
header +=[f"theorem lower : {len(rows)} ≤ sumRep {{t : ℕ | Nat.Powerful t}} {n} := by",
   f"  have cert := cert_lower {n} rows (by decide +kernel) (by decide +kernel)",
   "  exact cert","#print axioms lower",f"end Witness{n}","end OMA.SquarefulSum"]
(root/f"SquarefulAt{n}.lean").write_text("\n".join(header)+"\n",encoding="utf-8")
print(n,len(rows))
