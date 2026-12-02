import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod

/-!
Finite counting under a uniform bound on the sizes of selected fibres.
For squareful pairs, the key can record the sum and the gcd together.
-/

namespace OMA.FiniteFibres

open scoped BigOperators

variable {α β γ : Type*}

def fibreSize [DecidableEq β] (s : Finset α) (key : α → β) (b : β) : ℕ :=
  (s.filter fun a => key a = b).card

/-- At most `k` points can come from each selected key whose full fibre
has size at most `k`. -/
theorem card_small_inside [DecidableEq β] (s : Finset α) (key : α → β)
    (keys : Finset β) (k : ℕ) :
    ((s.filter fun a => fibreSize s key (key a) ≤ k).filter
         fun a => key a ∈ keys).card ≤ k * keys.card := by
  let bad := s.filter fun a => fibreSize s key (key a) ≤ k
  change (bad.filter fun a => key a ∈ keys).card ≤ k * keys.card
  rw [← Finset.sum_card_fiberwise_eq_card_filter bad keys key]
  calc
    _ ≤ ∑ _ ∈ keys, k := by
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : fibreSize s key b ≤ k
      · apply le_trans (Finset.card_le_card _) hb
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha, he⟩
        exact Finset.mem_filter.mpr ⟨Finset.filter_subset _ _ ha, he⟩
      · have hempty : (bad.filter fun a => key a = b) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro a ha
          rcases Finset.mem_filter.mp ha with ⟨ha, he⟩
          have hsmall := (Finset.mem_filter.mp ha).2
          exact hb (he ▸ hsmall)
        simp [hempty]
    _ = _ := by simp [Nat.mul_comm]

/-- Points with small full fibres are bounded by the number of selected
keys times the threshold, plus the total number outside those keys. -/
theorem card_small_le [DecidableEq β] (s : Finset α) (key : α → β)
    (keys : Finset β) (k : ℕ) :
    (s.filter fun a => fibreSize s key (key a) ≤ k).card ≤
      k * keys.card + (s.filter fun a => key a ∉ keys).card := by
  let bad := s.filter fun a => fibreSize s key (key a) ≤ k
  change bad.card ≤ _
  rw [← Finset.card_filter_add_card_filter_not (s := bad) (fun a => key a ∈ keys)]
  refine Nat.add_le_add (card_small_inside s key keys k) (Finset.card_le_card ?_)
  intro a ha
  rcases Finset.mem_filter.mp ha with ⟨ha, hk⟩
  exact Finset.mem_filter.mpr ⟨Finset.filter_subset _ _ ha, hk⟩

/-- When all first keys already lie in their prescribed set, only the
second key determines the exceptional outside population. -/
theorem card_small_pair_le [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (first : α → β) (second : α → γ)
    (firstKeys : Finset β) (secondKeys : Finset γ) (k : ℕ)
    (hfirst : ∀ a ∈ s, first a ∈ firstKeys) :
    (s.filter fun a =>
      fibreSize s (fun b => (first b, second b)) (first a, second a) ≤ k).card ≤
      k * (firstKeys.card * secondKeys.card) +
        (s.filter fun a => second a ∉ secondKeys).card := by
  have he :
      (s.filter fun a => (first a, second a) ∉ firstKeys ×ˢ secondKeys) =
        (s.filter fun a => second a ∉ secondKeys) := by
    ext a
    by_cases ha : a ∈ s
    · simp [ha, hfirst a ha, Finset.mem_product]
    · simp [ha]
  simpa only [Finset.card_product, he] using
    card_small_le s (fun a => (first a, second a)) (firstKeys ×ˢ secondKeys) k

#print axioms card_small_inside
#print axioms card_small_le
#print axioms card_small_pair_le

end OMA.FiniteFibres
