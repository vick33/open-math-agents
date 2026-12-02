"""Generate compact Pratt certificates for the least-prime witnesses and their digit-power sums."""
from pathlib import Path
import json,sys,math
from sympy import factorint,isprime
root=Path(__file__).parent
rows=[json.loads(line)["witness"] for line in Path(sys.argv[1]).read_text(encoding="utf-8-sig").splitlines()]
rows={int(z["prime"]):z for z in rows if z}
nodes={}
def add(n):
    if n in nodes:return
    assert isprime(n)
    if n<257:nodes[n]=None;return
    ds=[int(q) for q,e in factorint(n-1).items() for _ in range(e)]
    assert math.prod(ds)==n-1
    for q in set(ds):add(q)
    for a in range(2,n):
        if pow(a,n-1,n)==1 and all(pow(a,(n-1)//q,n)!=1 for q in set(ds)):break
    else:raise ValueError("base")
    nodes[n]=(a,ds)
for p,z in rows.items():
    add(p)
    for q in z["digit_totals"][:-1]:add(q)
def aslist(xs):return "["+",".join(map(str,xs))+"]"
def proofs(xs):return "⟨"+",".join(["p"+str(x) for x in xs]+["trivial"])+"⟩"
code=["import DigitPratt","import DigitRunObstruction","namespace DigitalPrimeRunEighteen", "open DigitalPrimeRuns"]
for n,cert in sorted(nodes.items()):
    if cert is None:code.append(f"private theorem p{n} : Nat.Prime {n} := by decide +kernel")
    else:
        a,ds=cert;ds.sort()
        code.extend([f"private theorem p{n} : Nat.Prime {n} :=",f"  prime_by_cert {n} {a} {aslist(ds)}",f"    {proofs(ds)} (by decide +kernel)"])
code.extend(["def initialPowers (n r : ℕ) :=","  (List.range r).map fun j=>powerSum (Nat.digits 10 n) (j+1)",""])
for p,z in sorted(rows.items()):
    r=z["run"];vals=z["digit_totals"][:-1];bad=z["digit_totals"][-1]
    a=int(min(factorint(bad)));assert 1<a<bad and bad%a==0
    code.extend([f"theorem digitalRun{r} : Nat.Prime {p} ∧ factorsPrime (initialPowers {p} {r}) ∧",
                 f"    ¬ (powerSum (Nat.digits 10 {p}) {r+1}).Prime := by",
                 f"  have h : initialPowers {p} {r} = {aslist(vals)} := by decide +kernel",
                 f"  have v : powerSum (Nat.digits 10 {p}) {r+1} = {bad} := by decide +kernel",
                 f"  rw [h,v]; refine ⟨p{p},{proofs(vals)},?_⟩",
                 f"  intro prime",
                 f"  have div : {a} ∣ {bad} := ⟨{bad//a},by decide +kernel⟩",
                 f"  have e := (Nat.dvd_prime_two_le prime (show 2≤{a} by decide)).mp div",
                 f"  exact (by decide : {a}≠{bad}) e",""])
code+=["end DigitalPrimeRunEighteen",f"#print axioms DigitalPrimeRunEighteen.digitalRun{max(x['run'] for x in rows.values())}"]
(root/"DigitRun18.lean").write_text("\n".join(code)+"\n",encoding="utf8")
(root/"pratt-nodes-18.json").write_text(json.dumps(nodes,sort_keys=True))
print("witnesses",len(rows),"prime certificates",len(nodes),"Lean bytes",(root/"DigitRun18.lean").stat().st_size)

