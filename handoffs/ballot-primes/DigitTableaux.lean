import Mathlib
open Polynomial Finset
namespace DigitTableaux

/-- The sum of the ratios of the Vandermonde weights after unit moves is the alphabet size. -/
theorem transition_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℚ)
    (hinj : Set.InjOn v s) :
    (∑ i ∈ s, (∏ j ∈ s.erase i, (v i + 1 - v j)) / (∏ j ∈ s.erase i, (v i - v j))) =
      s.card := by
  classical
  rcases s.eq_empty_or_nonempty with h0 | hne
  · simp [h0]
  let w := fun i ↦ v i - 1
  let P := Lagrange.nodal s w - Lagrange.nodal s v
  have hd : P.degree < s.card := by
    have := Polynomial.degree_sub_lt_left (p:=Lagrange.nodal s w) (q:=Lagrange.nodal s v)
      (by simp) Lagrange.nodal_ne_zero
      ((Lagrange.nodal_monic (s:=s) (v:=w)).leadingCoeff.trans
        (Lagrange.nodal_monic (s:=s) (v:=v)).leadingCoeff.symm)
    simpa [P] using this
  have coeff (f : ι → ℚ) :
      (Lagrange.nodal s f).coeff (s.card-1) = -(∑ j ∈ s, f j) := by
    have hn : 0 < (Lagrange.nodal s f).natDegree := by simpa using hne.card_pos
    rw [← Lagrange.natDegree_nodal (s:=s) (v:=f), ← Polynomial.nextCoeff_of_natDegree_pos hn]
    exact Polynomial.prod_X_sub_C_nextCoeff f
  have hp : P.coeff (s.card-1) = s.card := by
    rw [show P = Lagrange.nodal s w - Lagrange.nodal s v from rfl, coeff_sub, coeff, coeff]
    simp [w, Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ s, P.eval (v i) / (∏ j ∈ s.erase i, (v i-v j)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hh := Lagrange.eval_nodal_at_node (v:=v) hi
      rw [show P = Lagrange.nodal s w - Lagrange.nodal s v from rfl, eval_sub, hh, sub_zero,
        Lagrange.eval_nodal, ← Finset.mul_prod_erase s (fun j ↦ v i-w j) hi]
      simp only [w, sub_sub_eq_add_sub]
      ring_nf
    _ = P.coeff (s.card-1) := (Lagrange.coeff_eq_sum hinj hd).symm
    _ = _ := hp

/-- The gap to a chamber wall is the difference of the corresponding two prefix counts. -/
theorem wall_snoc {α : Type*} [DecidableEq α] (word : List α) (a b x : α) (h : ℤ) :
    (∀ i, ((word ++ [x]).take i).count b ≤ h + (((word ++ [x]).take i).count a : ℤ)) ↔
      (∀ i, (word.take i).count b ≤ h + ((word.take i).count a : ℤ)) ∧
        (word ++ [x]).count b ≤ h + ((word ++ [x]).count a : ℤ) := by
  constructor
  · intro hyp
    constructor
    · intro i
      by_cases hl : i ≤ word.length
      · simpa [List.take_append, Nat.sub_eq_zero_of_le hl] using hyp i
      · have hh := hyp word.length
        simpa [List.take_append, List.take_of_length_le (show word.length ≤ i by omega)] using hh
    · simpa only [List.take_of_length_le (le_refl _)] using hyp (word ++ [x]).length
  · rintro ⟨hl,hr⟩ i
    by_cases hle : i ≤ word.length
    · simpa [List.take_append, Nat.sub_eq_zero_of_le hle] using hl i
    · simpa [List.take_of_length_le (show (word ++ [x]).length ≤ i by simp; omega)] using hr
end DigitTableaux

#print axioms DigitTableaux.transition_sum
#print axioms DigitTableaux.wall_snoc
