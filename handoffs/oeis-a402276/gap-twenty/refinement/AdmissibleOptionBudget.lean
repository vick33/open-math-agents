import Mathlib
open Finset
namespace AdmissibleOptionBudget

/-- Keeping the packing of the other constraints reserves only their actual site weights.
Every leftover unit on a candidate's mandatory deletion sites can then be charged to it. -/
theorem exclude_option {α β : Type*} (others : Finset β) (deleted mandatory : Finset α)
    (weight : β → α → ℕ) (need : β → ℕ) (capacity allowance : ℕ)
    (hsite : ∀ i ∈ deleted, (∑ p ∈ others, weight p i) ≤ capacity)
    (hneed : ∀ p ∈ others, need p ≤ ∑ i ∈ deleted, weight p i)
    (hbudget : deleted.card ≤ allowance)
    (hlarge : capacity * allowance < (∑ p ∈ others, need p) +
      ∑ i ∈ mandatory, (capacity - ∑ p ∈ others, weight p i)) :
    ¬ mandatory ⊆ deleted := by
  intro included
  have hold := Finset.sum_le_sum hneed
  rw [Finset.sum_comm] at hold
  have hm : (∑ i ∈ mandatory, (capacity - ∑ p ∈ others, weight p i)) ≤
      ∑ i ∈ deleted, (capacity - ∑ p ∈ others, weight p i) :=
    Finset.sum_le_sum_of_subset_of_nonneg included (by intros; omega)
  have he : (∑ i ∈ deleted, ∑ p ∈ others, weight p i) +
      (∑ i ∈ deleted, (capacity - ∑ p ∈ others, weight p i)) =
      capacity * deleted.card := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ deleted, capacity := by
        apply Finset.sum_congr rfl
        intro i hi
        have := hsite i hi
        omega
      _ = _ := by simp [Nat.mul_comm]
  have hb : capacity * deleted.card ≤ capacity * allowance := Nat.mul_le_mul_left _ hbudget
  omega

end AdmissibleOptionBudget
#print axioms AdmissibleOptionBudget.exclude_option
