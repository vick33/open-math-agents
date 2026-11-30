import Mathlib

/-! Rotations with nested supports, in their order of action.
This file isolates the deterministic prefix bound used for OEIS A345453. -/

namespace OptimistPrefix
open Finset
variable {X : Type*} (A : ℕ → Set X) (x : ℕ → X)
  (nested : ∀ i, A (i+1) ⊆ A i)
  (skip : ∀ i, x i ∉ A i → x (i+1) = x i)

include nested skip

theorem no_return {i j : ℕ} (hij : i ≤ j) (h : x i ∉ A i) : x j ∉ A j := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    rw [skip k ih]
    exact fun hx => ih (nested k hx)

theorem active_prefix (n : ℕ) :
    ∃ r ≤ n, (∀ i < r, x i ∈ A i) ∧
      (∀ i, r ≤ i → i < n → x i ∉ A i) := by
  classical
  induction n with
  | zero => exact ⟨0, le_rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr, hyes, hno⟩ := ih
    by_cases hn : x n ∈ A n
    · have heq : r = n := by
        by_contra h
        have hlt : r < n := by omega
        exact no_return A x nested skip hr (hno r le_rfl hlt) hn
      subst r
      refine ⟨n+1, le_rfl, ?_, by omega⟩
      intro i hi
      by_cases he : i = n
      · simpa [he] using hn
      · exact hyes i (by omega)
    · refine ⟨r, by omega, hyes, ?_⟩
      intro i hri hi
      by_cases he : i = n
      · simpa [he] using hn
      · exact hno i hri (by omega)

/-- The displacement is close to one of the first n+1 prefix sums.
No independence or admissibility of individual rotations is assumed. -/
theorem displacement_prefix {G : Type*} [SeminormedAddCommGroup G]
    (coord : X → G) (shift : ℕ → G) (err : ℕ → ℝ)
    (err_nonneg : ∀ i, 0 ≤ err i)
    (acted : ∀ i, x i ∈ A i →
      ‖(coord (x (i+1)) - coord (x i)) - shift i‖ ≤ err i) (n : ℕ) :
    ∃ r ≤ n, ‖(coord (x n) - coord (x 0)) - ∑ i ∈ range r, shift i‖ ≤
      ∑ i ∈ range n, err i := by
  classical
  obtain ⟨r, hr, hyes, hno⟩ := active_prefix A x nested skip n
  have fixed : ∀ i, r ≤ i → i ≤ n → x i = x r := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      intro hkn
      rw [skip k (hno k hk (by omega))]
      exact ih (by omega)
  refine ⟨r, hr, ?_⟩
  rw [fixed n hr le_rfl]
  have atPrefix : ∀ t ≤ r, ‖(coord (x t) - coord (x 0)) - ∑ i ∈ range t, shift i‖ ≤
      ∑ i ∈ range t, err i := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      rw [sum_range_succ, sum_range_succ]
      have he : (coord (x (t+1)) - coord (x 0)) - ((∑ i ∈ range t, shift i) + shift t) =
          ((coord (x t) - coord (x 0)) - ∑ i ∈ range t, shift i) +
          ((coord (x (t+1)) - coord (x t)) - shift t) := by abel
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add (ih (by omega)) (acted t (hyes t (by omega))))
  exact (atPrefix r le_rfl).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) (fun i _ _ => err_nonneg i))

#print axioms displacement_prefix
end OptimistPrefix

