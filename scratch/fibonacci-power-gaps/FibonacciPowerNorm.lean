import Mathlib

/-! Exact norm identities for signed sums of two Fibonacci numbers. -/

namespace OMA.FibonacciPowerNorm


open scoped goldenRatio

def lucas : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n+2 => lucas (n+1)+lucas n

private theorem lucas_pos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ => rw [lucas]; omega

private theorem lucas_binet (n : ℕ) : (lucas n : ℝ) = φ^n + ψ^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simp [lucas,Real.goldenRatio_add_goldenConj]
  | more n h₀ h₁ =>
    rw [lucas,Int.cast_add,h₁,h₀]
    simp only [pow_add,pow_one,Real.goldenRatio_sq,Real.goldenConj_sq]
    ring


variable (j d : ℕ) {s : ℤ}

private theorem lucas_add_gap_lower (n : ℕ) : 2 ≤ lucas (n+2) := by
  rw [lucas]
  have h₀ := lucas_pos n
  have h₁ := lucas_pos (n+1)
  omega

private theorem lucas_gap_lower {d : ℕ} (h : 2 ≤ d) : 3 ≤ lucas d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  cases k with
  | zero => decide
  | succ k =>
    rw [show 2 + (k+1) = (k+1)+2 by omega,lucas]
    have h₀ := lucas_pos (k+1)
    have h₁ := lucas_add_gap_lower k
    rw [show k+1+1 = k+2 by omega]
    omega

/-- Binet's formulas give the norm simultaneously for the sum and
difference, over all nonnegative indices. -/
theorem signed_sum_norm (hs : s^2=1) :
    (lucas (j+d)+s*lucas j)^2 -
        5*((Nat.fib (j+d):ℤ)+s*(Nat.fib j:ℤ))^2 =
      4*(-1:ℤ)^j*((-1:ℤ)^d+1+s*lucas d) := by
  have hsR : (s:ℝ)^2=1 := by exact_mod_cast hs
  have hp (n : ℕ) : φ^n*ψ^n=(-1:ℝ)^n := by
    rw [← mul_pow,Real.goldenRatio_mul_goldenConj]
  have h5 : Real.sqrt (5:ℝ)^2=5 := Real.sq_sqrt (by norm_num)
  apply Int.cast_injective (α:=ℝ)
  push_cast
  rw [lucas_binet,lucas_binet,lucas_binet,
    Real.coe_fib_eq,Real.coe_fib_eq,← hp j,← hp d]
  simp only [pow_add]
  field_simp
  linear_combination
    ((φ^j*(φ^d+(s:ℝ))-ψ^j*(ψ^d+(s:ℝ)))^2)*h5 +
    (4*φ^j*ψ^j*(Real.sqrt 5)^2)*hsR

/-- Distinct positive gaps give a nonzero constant in the norm equation. -/
theorem signed_gap_constant_nonzero {d : ℕ} (hd : 0<d) (hs : s^2=1) :
    (-1:ℤ)^d+1+s*lucas d≠0 := by
  have hs' : s=1 ∨ s= -1 := by
    have hz : (s-1)*(s+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  rcases Nat.even_or_odd d with he|ho
  · have hL : 3 ≤ lucas d := lucas_gap_lower (by
      have hh := Nat.even_iff.mp he
      omega)
    rw [he.neg_one_pow]
    rcases hs' with rfl|rfl <;> simp <;> omega
  · have hL := lucas_pos d
    rw [ho.neg_one_pow]
    rcases hs' with rfl|rfl <;> simp <;> omega

/-- Each perfect power in a signed pair gives an integer point on an
explicit curve of the form Y²=5 X^(2p)+constant. -/
theorem perfect_power_norm {p y : ℕ} (hs : s^2=1)
    (hy : (Nat.fib (j+d):ℤ)+s*(Nat.fib j:ℤ)=(y:ℤ)^p) :
    (lucas (j+d)+s*lucas j)^2 =
      5*(y:ℤ)^(2*p)+4*(-1:ℤ)^j*((-1:ℤ)^d+1+s*lucas d) := by
  have h := signed_sum_norm j d hs
  rw [hy,← pow_mul,mul_comm p 2] at h
  linarith

#print axioms signed_sum_norm
#print axioms signed_gap_constant_nonzero
#print axioms perfect_power_norm

end OMA.FibonacciPowerNorm

