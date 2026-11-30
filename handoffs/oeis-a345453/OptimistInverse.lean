import Mathlib

/-! Counting offsets for inverse steps of OEIS A345453 on the active positions.
Rank the currently active positions in increasing order and identify their ranks
with the cyclic group. The new state is x ↦ q (x + t). -/
namespace OptimistInverse
open Finset
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def badOffsets (q : G → G) : Finset G :=
  Finset.univ.image fun y => y - q y

theorem mem_badOffsets (q : G → G) (t : G) :
    t ∈ badOffsets q ↔ ∃ x : G, q (x + t) = x := by
  simp only [badOffsets, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨q y, by simpa only [add_sub_cancel] using (show q y = q y from rfl)⟩
  · rintro ⟨x, hx⟩
    exact ⟨x + t, by rw [hx]; abel⟩

theorem first_home_and_derangement (q : G → G) (t : G) :
    ((q (0 + t) = t) ∧ ∀ x : G, q (x + t) ≠ x) ↔
      q t = t ∧ t ∉ badOffsets q := by
  simp only [zero_add, mem_badOffsets, not_exists]

theorem admissible_count (q : G → G) (homes : Finset G) :
    (homes.filter (fun t => ∀ x : G, q (x + t) ≠ x)).card +
      (homes ∩ badOffsets q).card = homes.card := by
  have heq : homes.filter (fun t => ∀ x : G, q (x + t) ≠ x) = homes \ badOffsets q := by
    ext t
    simp [Finset.mem_sdiff, mem_badOffsets]
  rw [heq]
  exact Finset.card_sdiff_add_card_inter homes (badOffsets q)

theorem failed_choices_le (q : G → G) (homes : Finset G) {I : Type*}
    [DecidableEq I] (centers : Finset I) (arc : I → Finset G) (width : ℕ)
    (covered : badOffsets q ⊆ centers.biUnion arc)
    (size : ∀ i ∈ centers, (arc i).card ≤ width) :
    (homes ∩ badOffsets q).card ≤ centers.card * width := by
  calc
    _ ≤ (centers.biUnion arc).card := card_le_card (fun _ hx => covered (mem_inter.mp hx).2)
    _ ≤ ∑ i ∈ centers, (arc i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ centers, width := sum_le_sum size
    _ = _ := by simp

/-- After summing the residual-transposition family, this gap proves that
the two-step column exceeds the one-step column whenever n = t + 6. -/
theorem transposition_family_gap (t : ℕ) :
    let n : ℤ := t + 6
    (n-2) * 2^(t+5) + 1 <
      (n^3-9*n^2+34*n-56) * 2^(t+2) + 4 := by
  dsimp only
  have hpow : (2:ℤ)^(t+5) = 8 * 2^(t+2) := by
    rw [show t+5=t+2+3 by omega, pow_add]
    ring
  rw [hpow]
  have hid : ((t:ℤ)+6)^3 - 9*((t:ℤ)+6)^2 + 34*((t:ℤ)+6) - 56 -
      8*((t:ℤ)+6-2) = (t:ℤ)^3 + 9*t^2 + 26*t + 8 := by ring
  have hnon : 0 ≤ (((t:ℤ)+6)^3 - 9*((t:ℤ)+6)^2 + 34*((t:ℤ)+6) - 56 -
      8*((t:ℤ)+6-2)) * (2:ℤ)^(t+2) := by
    rw [hid]
    positivity
  linarith

end OptimistInverse
