import FormalConjecturesForMathlib.Geometry.Metric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
An affine-line cover gives a lower bound for pinned distances.
For k lines each nonzero distance has multiplicity at most 2k.
This gives the sharp logarithmic order in the averaging conjecture
when the number of lines is O(sqrt(log n)).

Source problem: https://www.erdosproblems.com/604
Lean formalization by @vick33.
-/

open scoped BigOperators
open Finset

namespace Erdos604LineCover

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem distance_square_on_line (p v x : E) (t : ℝ) :
    dist (p + t • v) x ^ 2 =
      ‖p - x‖ ^ 2 + 2 * t * (@inner ℝ E _ (p - x) v) + t ^ 2 * ‖v‖ ^ 2 := by
  rw [dist_eq_norm, show p + t • v - x = (p - x) + t • v by abel,
    norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem eq_of_same_distances {p v x : E} (hv : v ≠ 0) {r s t : ℝ} (hrs : r ≠ s)
    (hs : dist (p + s • v) x = dist (p + r • v) x)
    (ht : dist (p + t • v) x = dist (p + r • v) x) :
    t = r ∨ t = s := by
  by_cases htr : t = r
  · exact Or.inl htr
  right
  have hs2 := congrArg (fun z : ℝ => z ^ 2) hs
  have ht2 := congrArg (fun z : ℝ => z ^ 2) ht
  simp only [distance_square_on_line] at hs2 ht2
  have hs' : (s - r) * (2 * (@inner ℝ E _ (p - x) v) + (s + r) * ‖v‖ ^ 2) = 0 := by
    linear_combination hs2
  have ht' : (t - r) * (2 * (@inner ℝ E _ (p - x) v) + (t + r) * ‖v‖ ^ 2) = 0 := by
    linear_combination ht2
  have hs0 := (mul_eq_zero.mp hs').resolve_left (sub_ne_zero.mpr hrs.symm)
  have ht0 := (mul_eq_zero.mp ht').resolve_left (sub_ne_zero.mpr htr)
  have hz : (t - s) * ‖v‖ ^ 2 = 0 := by
    linear_combination ht0 - hs0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)))

open Classical in
/-- A line meets any sphere in at most two points. -/
theorem card_of_dist_and_on_line (A : Finset E) (p v x : E) (d : ℝ) (hv : v ≠ 0) :
    ((A.filter (fun y => dist y x = d)).filter (fun y => ∃ t : ℝ, y = p + t • v)).card ≤ 2 := by
  classical
  let F := (A.filter (fun y => dist y x = d)).filter (fun y => ∃ t : ℝ, y = p + t • v)
  change F.card ≤ 2
  by_cases hF : F.Nonempty
  · obtain ⟨y, hy⟩ := hF
    by_cases hz : ∃ z ∈ F, z ≠ y
    · obtain ⟨z, hz, hzy⟩ := hz
      have hyD := (mem_filter.mp (mem_filter.mp hy).1).2
      have hzD := (mem_filter.mp (mem_filter.mp hz).1).2
      obtain ⟨r, hr⟩ := (mem_filter.mp hy).2
      obtain ⟨s, hs⟩ := (mem_filter.mp hz).2
      have hrs : r ≠ s := by
        intro he
        exact hzy (by rw [hr, hs, he])
      have hsubset : F ⊆ {y, z} := by
        intro a ha
        have haD := (mem_filter.mp (mem_filter.mp ha).1).2
        obtain ⟨t, ht⟩ := (mem_filter.mp ha).2
        rw [hr] at hyD
        rw [hs] at hzD
        rw [ht] at haD
        rcases eq_of_same_distances hv hrs (hzD.trans hyD.symm) (haD.trans hyD.symm) with h | h
        · rw [ht, h, ← hr]
          exact mem_insert_self _ _
        · rw [ht, h, ← hs]
          exact mem_insert_of_mem (mem_singleton_self _)
      exact (card_le_card hsubset).trans (by
        rw [card_insert_of_notMem (by simpa [ne_comm] using hzy)]
        simp)
    · have hsubset : F ⊆ {y} := by
        intro z hzmem
        exact mem_singleton.mpr (by by_contra hne; exact hz ⟨z, hzmem, hne⟩)
      exact (card_le_card hsubset).trans (by simp)
  · simp [not_nonempty_iff_eq_empty.mp hF]

/-- Every pin sees at least ((|A|-1)/(2k)) positive distances if (k) lines cover (A). -/
theorem card_sub_one_le_distances_of_line_cover (A : Finset E) {k : ℕ}
    (p v : Fin k → E) (hv : ∀ i, v i ≠ 0)
    (hcover : ∀ y ∈ A, ∃ i : Fin k, ∃ t : ℝ, y = p i + t • v i)
    (x : E) :
    A.card - 1 ≤ 2 * k * distinctDistancesFrom A x := by
  classical
  let B := A.erase x
  let D := B.image (fun y => dist y x)
  let fiber (d : ℝ) := B.filter (fun y => dist y x = d)
  let onLine (d : ℝ) (i : Fin k) := (fiber d).filter (fun y => ∃ t : ℝ, y = p i + t • v i)
  have hbound (d : ℝ) : (fiber d).card ≤ 2 * k := by
    have hsub : fiber d ⊆ univ.biUnion (onLine d) := by
      intro y hy
      obtain ⟨i, t, ht⟩ := hcover y (mem_of_mem_erase (mem_filter.mp hy).1)
      exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hy, t, ht⟩⟩
    calc
      (fiber d).card ≤ (univ.biUnion (onLine d)).card := card_le_card hsub
      _ ≤ ∑ i : Fin k, (onLine d i).card := card_biUnion_le
      _ ≤ ∑ i : Fin k, 2 := sum_le_sum (fun i _ =>
        card_of_dist_and_on_line B (p i) (v i) x d (hv i))
      _ = 2 * k := by simp [Nat.mul_comm]
  have hsum : B.card = ∑ d ∈ D, (fiber d).card := card_eq_sum_card_image (fun y => dist y x) B
  have hcard : A.card - 1 ≤ B.card := by
    by_cases hx : x ∈ A
    · exact (card_erase_of_mem hx).ge
    · rw [show B = A from erase_eq_of_notMem hx]
      exact Nat.sub_le _ _
  change A.card - 1 ≤ 2 * k * D.card
  calc
    A.card - 1 ≤ ∑ d ∈ D, (fiber d).card := hcard.trans_eq hsum
    _ ≤ ∑ d ∈ D, 2 * k := sum_le_sum (fun d _ => hbound d)
    _ = 2 * k * D.card := by simp [Nat.mul_comm]

/-- If a large subset is covered by a small number of lines, the bound
holds at every pin of the original set, including pins outside the subset. -/
theorem sum_distances_of_covered_subset (A B : Finset E) (hBA : B ⊆ A) {k : ℕ}
    (p v : Fin k → E) (hv : ∀ i, v i ≠ 0)
    (hcover : ∀ y ∈ B, ∃ i : Fin k, ∃ t : ℝ, y = p i + t • v i) :
    A.card * (B.card - 1) ≤ 2 * k * ∑ x ∈ A, distinctDistancesFrom A x := by
  classical
  have hmono (x : E) : distinctDistancesFrom B x ≤ distinctDistancesFrom A x := by
    unfold distinctDistancesFrom
    apply card_le_card (image_subset_image ?_)
    exact erase_subset_erase x hBA
  calc
    A.card * (B.card - 1) = ∑ _x ∈ A, (B.card - 1) := by simp
    _ ≤ ∑ x ∈ A, 2 * k * distinctDistancesFrom A x :=
      sum_le_sum (fun x _ => (card_sub_one_le_distances_of_line_cover B p v hv hcover x).trans
        (Nat.mul_le_mul_left _ (hmono x)))
    _ = 2 * k * ∑ x ∈ A, distinctDistancesFrom A x := by rw [Finset.mul_sum]

/-- The line-cover case of the sharp average bound with an explicit constant. -/
theorem sqrt_log_average_of_line_cover (A : Finset E) (hA : 2 ≤ A.card)
    {k : ℕ} {C : ℝ} (hC : 0 < C) (hk : (k : ℝ) ≤ C * (Real.log (A.card : ℝ)).sqrt)
    (p v : Fin k → E) (hv : ∀ i, v i ≠ 0)
    (hcover : ∀ y ∈ A, ∃ i : Fin k, ∃ t : ℝ, y = p i + t • v i) :
    (1 / (4 * C)) * (A.card : ℝ) ^ 2 / (Real.log (A.card : ℝ)).sqrt ≤
      ((∑ x ∈ A, distinctDistancesFrom A x : ℕ) : ℝ) := by
  let n := A.card
  let T := ∑ x ∈ A, distinctDistancesFrom A x
  let L := (Real.log (n : ℝ)).sqrt
  have hL : 0 < L := Real.sqrt_pos.2 (Real.log_pos (by dsimp [n]; exact_mod_cast (show 1 < A.card by omega)))
  have hp := sum_distances_of_covered_subset A A (by rfl) p v hv hcover
  have hN : n ^ 2 ≤ 4 * k * T := calc
    n ^ 2 = n * n := pow_two _
    _ ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n (by dsimp [n]; omega)
    _ = 2 * (n * (n - 1)) := by ring
    _ ≤ 2 * (2 * k * T) := Nat.mul_le_mul_left 2 hp
    _ = 4 * k * T := by ring
  have hreal : (n : ℝ) ^ 2 ≤ (4 * C * L) * (T : ℝ) := calc
    (n : ℝ) ^ 2 ≤ 4 * (k : ℝ) * (T : ℝ) := by exact_mod_cast hN
    _ ≤ 4 * (C * L) * (T : ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk (by norm_num)) (by positivity)
    _ = _ := by ring
  have h4 : 0 < 4 * C := by positivity
  change 1 / (4 * C) * (n : ℝ) ^ 2 / L ≤ (T : ℝ)
  calc
    1 / (4 * C) * (n : ℝ) ^ 2 / L = (n : ℝ) ^ 2 / (4 * C * L) := by
      field_simp [h4.ne', hL.ne']
    _ ≤ (T : ℝ) := (div_le_iff₀ (mul_pos h4 hL)).2 (by simpa [mul_comm] using hreal)

#print axioms card_of_dist_and_on_line
#print axioms card_sub_one_le_distances_of_line_cover
#print axioms sum_distances_of_covered_subset
#print axioms sqrt_log_average_of_line_cover

end Erdos604LineCover

