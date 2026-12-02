import Mathlib
namespace DigitalPrimeRuns

def powerSum (digits : List ℕ) (k : ℕ) := (digits.map fun d=>d^k).sum

theorem frobenius_digit_sum (digits : List ℕ) (p : ℕ) (hp : p.Prime) :
    (powerSum digits p : ZMod p) = (digits.sum : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  induction digits with
  | nil => simp [powerSum]
  | cons d ds ih =>
    simpa [powerSum,Nat.cast_add,Nat.cast_pow,ZMod.pow_card] using
      congrArg (fun z : ZMod p=>(d : ZMod p)+z) ih

private theorem self_le_pow (d k : ℕ) (hk : 0<k) : d ≤ d^k := by
  by_cases h : d=0
  · simp [h]
  · simpa using Nat.pow_le_pow_right (n:=d) (show 0<d by omega) (show 1≤k by omega)

theorem powerSum_ge_sum (digits : List ℕ) {k : ℕ} (hk : 0<k) :
    digits.sum ≤ powerSum digits k := by
  induction digits with
  | nil => simp [powerSum]
  | cons d ds ih =>
    simpa [powerSum] using Nat.add_le_add (self_le_pow d k hk) ih

theorem powerSum_gt_sum (digits : List ℕ) {k : ℕ} (hk : 2≤k)
    (h : ∃ d ∈ digits, 2≤d) : digits.sum < powerSum digits k := by
  induction digits with
  | nil => simp at h
  | cons d ds ih =>
    obtain ⟨v,hv,hh⟩:=h
    rcases List.mem_cons.mp hv with e | tail
    · subst v
      have m:=Nat.pow_le_pow_right (n:=d) (by omega) hk
      have dd : d < d^2 := by nlinarith
      have L:=powerSum_ge_sum ds (k:=k) (by omega)
      simpa only [powerSum,List.map_cons,List.sum_cons] using Nat.add_lt_add_of_lt_of_le (dd.trans_le m) L
    · simpa only [powerSum,List.map_cons,List.sum_cons] using
        Nat.add_lt_add_of_le_of_lt (self_le_pow d k (by omega)) (ih ⟨v,tail,hh⟩)

theorem first_sum_obstruction (digits : List ℕ) (hp : digits.sum.Prime)
    (h : ∃ d ∈ digits, 2≤d) : ¬ (powerSum digits digits.sum).Prime := by
  have H := frobenius_digit_sum digits digits.sum hp
  have D : digits.sum ∣ powerSum digits digits.sum := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa using H
  have lt:=powerSum_gt_sum digits hp.two_le h
  intro prime
  exact lt.ne ((Nat.prime_dvd_prime_iff_eq hp prime).mp D)

end DigitalPrimeRuns
#print axioms DigitalPrimeRuns.first_sum_obstruction
