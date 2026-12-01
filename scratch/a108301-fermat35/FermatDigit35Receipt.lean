import Mathlib

/-! Arithmetic checks on the streamed n=35 Fermat digit receipt. -/

namespace OMA.FermatDigit35Receipt

def histogram : Fin 10 → ℕ :=
  ![1034352598,1034373844,1034329651,1034316857,1034306608,
    1034348195,1034336310,1034339400,1034310093,1034298336]

theorem total : (∑ i : Fin 10, histogram i) = 10343311892 := by decide +kernel

theorem weighted_total : (∑ i : Fin 10, i.val * histogram i) = 46544510552 := by
  decide +kernel

theorem factorization : (46544510552 : ℕ) = 2^3 * 181 * 32143999 := by decide

theorem factors_prime : Nat.Prime 181 ∧ Nat.Prime 32143999 := by norm_num

theorem composite : ¬ Nat.Prime (46544510552 : ℕ) := by
  intro h
  have hh : 2 ∣ 46544510552 := by decide
  have := (Nat.dvd_prime h).mp hh
  omega

end OMA.FermatDigit35Receipt

#print axioms OMA.FermatDigit35Receipt.total
#print axioms OMA.FermatDigit35Receipt.weighted_total
#print axioms OMA.FermatDigit35Receipt.factors_prime
#print axioms OMA.FermatDigit35Receipt.composite

