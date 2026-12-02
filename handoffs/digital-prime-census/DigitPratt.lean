import Mathlib
import Mathlib.NumberTheory.LucasPrimality
namespace DigitalPrimeRuns

def powResidue (n a e : ℕ) : ℕ :=
  if _h : e=0 then 1 else
    let x:=powResidue n a (e/2)
    if e%2=0 then x*x%n else x*x*a%n
termination_by e
decreasing_by omega

theorem powResidue_cast (n a e : ℕ) :
    (powResidue n a e : ZMod n) = (a : ZMod n)^e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powResidue]
    split_ifs with h even
    · simp [h]
    · have H:=ih (e/2) (by omega)
      simp only [ZMod.natCast_mod,Nat.cast_mul,H]
      conv_rhs => rw [show e=e/2+e/2 by omega,pow_add]
    · have H:=ih (e/2) (by omega)
      simp only [ZMod.natCast_mod,Nat.cast_mul,H]
      conv_rhs => rw [show e=e/2+e/2+1 by omega,pow_succ,pow_add]

def factorsPrime : List ℕ→Prop
  | [] => True
  | q::qs => q.Prime ∧ factorsPrime qs

private theorem factor_member {q : ℕ} (hq : q.Prime) (qs : List ℕ) (allp : factorsPrime qs)
    (divides : q ∣ qs.prod) : q∈qs := by
  induction qs with
  | nil => exact False.elim (hq.not_dvd_one (by simpa using divides))
  | cons a t ih =>
    rcases allp with ⟨pa,pt⟩
    rcases hq.dvd_mul.mp (show q ∣ a*t.prod by simpa using divides) with one|two
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq pa).mp one))
    · exact List.mem_cons.mpr (Or.inr (ih pt two))

def prattCheck (n a : ℕ) (qs : List ℕ) : Bool :=
  (qs.prod==n-1) && decide ((powResidue n a (n-1) : ZMod n)=1) &&
    qs.all fun q=>decide ((powResidue n a ((n-1)/q) : ZMod n)≠1)

theorem prime_by_cert (n a : ℕ) (qs : List ℕ) (allp : factorsPrime qs)
    (checked : prattCheck n a qs=true) : n.Prime := by
  simp only [prattCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at checked
  apply lucas_primality n (a:ZMod n)
  · simpa only [powResidue_cast] using checked.1.2
  · intro q hq hdiv
    have mem:=factor_member hq qs allp (by rw [checked.1.1];exact hdiv)
    simpa only [powResidue_cast] using checked.2 q mem

example : Nat.Prime 97 := prime_by_cert 97 5 [2,2,2,2,2,3]
  ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_three,trivial⟩
  (by decide +kernel)

end DigitalPrimeRuns
#print axioms DigitalPrimeRuns.prime_by_cert
