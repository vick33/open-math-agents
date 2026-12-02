import Mathlib

open scoped BigOperators

namespace OMA.SparseSupport

/-- A constant off-diagonal Gram matrix with a strictly greater diagonal separates weights.
    This is the linear-algebra step for the conjugates of a valuation on a generic sparse symbol. -/
theorem incidence_separates {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : κ → ι → ℚ) (a : ι → ℚ) (r l : ℚ)
    (hr : l < r) (hl : 0 ≤ l)
    (hgram : ∀ i j, ∑ k, M k i * M k j = if i = j then r else l)
    (hrow : ∀ k, ∑ j, a j * M k j = 0) : ∀ i, a i = 0 := by
  classical
  have heq (i : ι) : (r-l)*a i + l*(∑ j, a j) = 0 := by
    calc
      _ = ∑ j, (if i = j then (r-l)*a j else 0) + ∑ j, l*a j := by
        simp [Finset.mul_sum]
      _ = ∑ j, ((if i = j then r-l else 0) + l) * a j := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        split_ifs <;> ring
      _ = ∑ j, (∑ k, M k i * M k j) * a j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hgram]
        split_ifs <;> ring
      _ = ∑ k, M k i * (∑ j, a j * M k j) := by
        simp only [Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = 0 := by simp [hrow]
  have hsum : ∑ j, a j = 0 := by
    have hz : (r-l + (Fintype.card ι : ℚ)*l)*(∑ j, a j) = 0 := by
      calc
        _ = ∑ i, ((r-l)*a i + l*(∑ j, a j)) := by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul]
          ring
        _ = 0 := by simp [heq]
    have hp : 0 < r-l + (Fintype.card ι : ℚ)*l := by positivity
    exact (mul_eq_zero.mp hz).resolve_left hp.ne'
  intro i
  have hi := heq i
  rw [hsum,mul_zero,add_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_left (sub_pos.mpr hr).ne'

#print axioms incidence_separates

end OMA.SparseSupport
