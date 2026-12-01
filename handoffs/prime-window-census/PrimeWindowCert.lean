import Mathlib
namespace OMA.PrimeWindowCert
/-- Binary modular exponentiation with an explicit digit bound. -/
def residue (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 1
  | d+1,a,k =>
    let r := residue n d (a*a%n) (k/2)
    if k%2=0 then r else r*a%n
theorem cast_residue (n d a k : ℕ) (hk : k<2^d) :
    (residue n d a k : ZMod n) = (a : ZMod n)^k := by
  induction d generalizing a k with
  | zero =>
    have h : k=0 := by simpa using hk
    simp [residue,h]
  | succ d ih =>
    rw [pow_succ] at hk
    have le : k/2<2^d := by omega
    have r := ih (a*a%n) (k/2) le
    simp only [ZMod.natCast_mod,Nat.cast_mul] at r
    rw [residue]
    by_cases h : k%2=0
    · rw [if_pos h,r,← sq,← pow_mul,show 2*(k/2)=k by omega]
    · rw [if_neg h,ZMod.natCast_mod,Nat.cast_mul,r,← sq,← pow_mul,← pow_succ,
        show 2*(k/2)+1=k by omega]

theorem prime_in_factors {q : ℕ} (hq : q.Prime) (xs : List ℕ)
    (hp : ∀ t∈xs,Nat.Prime t) (hd : q∣xs.prod) : q∈xs := by
  induction xs with
  | nil => simp at hd; exact (hq.ne_one hd).elim
  | cons a xs ih =>
    rw [List.prod_cons,hq.dvd_mul] at hd
    rcases hd with h|h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hp _ (by simp))).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun t ht => hp _ (by simp [ht])) h)

theorem prime_from_table (n a d : ℕ) (hn : 1<n) (bound : n-1<2^d)
    (xs : List ℕ) (prodEq : xs.prod=n-1) (primeFactors : ∀ t∈xs,Nat.Prime t)
    (fermat : residue n d a (n-1)=1)
    (proper : xs.all (fun q => decide (residue n d a ((n-1)/q) % n ≠ 1))=true) : n.Prime := by
  apply lucas_primality n (a : ZMod n)
  · rw [← cast_residue n d a _ bound,fermat,Nat.cast_one]
  · intro q hq hdiv eq
    have mem := prime_in_factors hq xs primeFactors (prodEq.symm ▸ hdiv)
    have h := List.all_eq_true.mp proper q mem
    have bb := lt_of_le_of_lt (Nat.div_le_self (n-1) q) bound
    rw [← cast_residue n d a _ bb] at eq
    have nn : (1:ℕ)%n=1 := Nat.mod_eq_of_lt hn
    have eq1 : ((residue n d a ((n-1)/q) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by simpa using eq
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq1
    change residue n d a ((n-1)/q)%n = 1%n at hh
    exact (of_decide_eq_true h) (hh.trans nn)

#print axioms prime_from_table
end OMA.PrimeWindowCert
