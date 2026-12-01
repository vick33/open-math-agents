from pathlib import Path
import math,sys
w=Path(__file__).parent
A,B=map(int,sys.argv[1:3])
name=sys.argv[3]
def factors(n):
    v=[];p=2
    while p*p<=n:
        while n%p==0:v.append(p);n//=p
        p=3 if p==2 else p+2
    if n>1:v.append(n)
    return v
xs=[p for p in range(A,B+1) if factors(p)==[p]]
assert xs[0]==A and xs[-1]==B
all_sums=sorted({p+q for p in xs for q in xs})
sf={n:factors(n) for n in all_sums}
assert all(len(y)==len(set(y)) for y in sf.values())
known=set();lines=["import PrimeWindowCert","import RankedPrimeWindow",f"namespace OMA.{name}","open OMA.PrimeWindowCert","set_option maxHeartbeats 0","set_option maxRecDepth 262144","set_option Elab.async false"]
def display(xs):return "["+",".join(map(str,xs))+"]"
def cases(values,hn="hm"):
    return f"simp only [List.mem_cons,List.not_mem_nil,or_false] at {hn}\n  rcases {hn} with "+ " | ".join(["rfl"]*len(values))
def proof_all(values):
    return "by\n    intro u hu\n    "+cases(values,"hu").replace("\n  ","\n    ")+"\n"+"\n".join(f"    · exact certified{v}" for v in values)
def certify(p):
    if p in known:return
    if p<120:
        lines.append(f"theorem certified{p} : Nat.Prime {p} := by decide +kernel")
    else:
        f=factors(p-1)
        for q in set(f):certify(q)
        g=next(a for a in range(2,p) if pow(a,p-1,p)==1 and all(pow(a,(p-1)//q,p)!=1 for q in f))
        lines.append(f"theorem certified{p} : Nat.Prime {p} := prime_from_table {p} {g} {p.bit_length()} (by decide) (by decide) {display(f)} (by decide) ("+proof_all(f)+") (by decide +kernel) (by decide +kernel)")
    known.add(p)
for p in sorted(set(xs)|{p for v in sf.values() for p in v}):certify(p)
def sqterm(f):
    if len(f)==1:return f"certified{f[0]}.squarefree"
    a=f[0];b=math.prod(f[1:])
    return f"(Nat.squarefree_mul (by decide +kernel : Nat.Coprime {a} {b})).mpr ⟨certified{a}.squarefree,{sqterm(f[1:])}⟩"
for n,f in sf.items():lines.append(f"theorem sf{n} : Squarefree {n} := {sqterm(f)}")
lines.append(f"def primes : List ℕ := {display(xs)}")
lines.append("theorem members_prime : ∀ p∈primes,Nat.Prime p := "+proof_all(xs).replace("simp only [List.mem_cons","simp only [primes,List.mem_cons"))
lines+=["theorem good {p q : ℕ} (h : p∈primes) (h' : q∈primes) : Squarefree (p+q) := by",
    "  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at h h'",
    "  rcases h with "+" | ".join(["rfl"]*len(xs))]
for p in xs:
    lines+=["  · rcases h' with "+" | ".join(["rfl"]*len(xs))]+[f"    · exact sf{p+q}" for q in xs]
divs=[0 if n in xs else factors(n)[0] for n in range(A,B+1)]
def tree(v,start=0):
    if v.count(v[0])==len(v):return str(v[0])
    k=len(v)//2
    return f"(if i<{start+k} then {tree(v[:k],start)} else {tree(v[k:],start+k)})"
lines+=[f"def divisor (i : ℕ) : ℕ := {tree(divs)}",f"def covers (i : ℕ) : Bool := decide ({A}+i ∈ primes) || (decide (2≤divisor i) && decide (divisor i<{A}+i) && decide (({A}+i)%(divisor i)=0))",
    f"theorem segment : (List.range {B-A+1}).all covers=true := by decide +kernel",
    f"theorem all_primes {{p : ℕ}} (h : p.Prime) (ha : {A}≤p) (hb : p≤{B}) : p∈primes := by",
    f"  have hh := List.all_eq_true.mp segment (p-{A}) (List.mem_range.mpr (by omega))",
    f"  simp only [covers,show {A}+(p-{A})=p by omega,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh",
    f"  rcases hh with hmem | ⟨⟨hlo,hhi⟩,hd⟩",
    "  · exact hmem",
    "  · rcases h.eq_one_or_self_of_dvd _ (Nat.dvd_iff_mod_eq_zero.mpr hd) with e|e <;> omega",
    f"theorem ranked : ∃ n : ℕ, 0<n ∧ (∀ i≤{len(xs)-1}, {A}≤Nat.nth Nat.Prime (n+i-1) ∧ Nat.nth Nat.Prime (n+i-1)≤{B}) ∧",
    f"    (∀ i≤{len(xs)-1}, ∀ j≤{len(xs)-1}, Squarefree (Nat.nth Nat.Prime (n+i-1)+Nat.nth Nat.Prime (n+j-1))) := by",
    f"  have bounds : primes.all (fun p => decide ({A}≤p ∧ p≤{B}))=true := by decide +kernel",
    f"  have subset : primes.toFinset ⊆ (Finset.Icc {A} {B}).filter Nat.Prime := by",
    "    intro p hp",
    "    have mem := List.mem_toFinset.mp hp",
    "    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (of_decide_eq_true (List.all_eq_true.mp bounds p mem)),members_prime p mem⟩",
    f"  have card : {len(xs)} ≤ primes.toFinset.card := by decide +kernel",
    f"  obtain ⟨n,hn,hr,_⟩ := OMA.RankedPrimeWindow.consecutive_primes_of_card (m:={len(xs)-1}) (card.trans (Finset.card_le_card subset))",
    "  refine ⟨n,hn,hr,?_⟩","  intro i hi j hj",
    "  exact good (all_primes (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _) (hr i hi).1 (hr i hi).2) (all_primes (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _) (hr j hj).1 (hr j hj).2)",
    "#print axioms ranked",f"end OMA.{name}"]
(w/(name+".lean")).write_text("\n".join(lines)+"\n",encoding="utf-8")
print("consecutive primes",xs,"distinct sums",len(sf),"certified prime factors",len(known))

