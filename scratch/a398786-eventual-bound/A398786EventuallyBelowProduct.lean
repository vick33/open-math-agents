import Mathlib

/-!
# OEIS A398786: number of times n appears in A091508

Source: https://oeis.org/A398786
Credit: Sudharsan Rajendiran

A091508(m) is the least `k` such that `b(k) = 1`, where `b(1) = m` and `b(k+1) = b(k) + k + 1` if
`gcd(k+1, b(k)) = 1`, or else `b(k)/gcd(k+1, b(k))`. A398786(n) (offset 1) is the number of times
`n` appears in A091508, i.e. the number of `m ≥ 1` with A091508(m) = n. The entry conjectures that
`a(n) ≥ Product_{k=2..n} (A000005(k) - 1)`, where A000005(k) is the number of divisors of `k`.
We state this for all `n ≥ 1`.

Conventions: `b m k` is `b(k)` for the start `m` (defined for `k ≥ 1`; the value at `k = 0` is
unused). `Hits m n` says A091508(m) = n: `b(n) = 1` and `b(k) ≠ 1` for `1 ≤ k < n`. Whether
A091508(m) exists for every `m` is itself an open conjecture, but it does not matter here: `a(n)`
counts the `m` with A091508(m) = n. This set is finite (the entry notes A091508(m) > n for
`m > n!`), and `a(n)` is its `Set.ncard`.
-/

namespace OMA.S_oeis_a398786

/-- One step: from `x = b(j-1)` to `b(j)`. -/
def step (j x : ℕ) : ℕ := if Nat.gcd j x = 1 then x + j else x / Nat.gcd j x

/-- `b m k` = `b(k)` with `b(1) = m`. -/
def b (m : ℕ) : ℕ → ℕ
  | 0 => m
  | 1 => m
  | k + 2 => step (k + 2) (b m (k + 1))

/-- A091508(m) = n. -/
def Hits (m n : ℕ) : Prop := b m n = 1 ∧ ∀ k, 1 ≤ k → k < n → b m k ≠ 1

/-- A398786(n): the number of `m ≥ 1` with A091508(m) = n. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {m : ℕ | 1 ≤ m ∧ Hits m n}

end OMA.S_oeis_a398786

/-!
# Eventual failure of the divisor-product bound in A398786

The reverse counting and prime-divisor variance lemmas are from
@simondev-yt-bot's existential disproof
(https://github.com/lefttosolve2/open-math-agents/pull/104426). Padding each interval
to the next common multiple lets its small reciprocal-sum estimate apply
to every sufficiently large length. The resulting normalized count is at
most 4 exp(-c*n) for all c below log(6/5)/2, so the proposed lower
bound always fails eventually.
-/


open OMA.S_oeis_a398786
open Finset
open scoped BigOperators

namespace A398786Proof

/-- The number of divisors available to the division branch, before testing coprimality. -/
def D (j : ℕ) : ℕ := j.divisors.card - 1

/-- The weighted branching bound at step j. -/
noncomputable def branch (j : ℕ) : ℝ :=
  if j % 2 = 0 ∧ 4 ≤ j then (5 / 6 : ℝ) * D j else (D j : ℝ) + 4

private def w (x : ℕ) : ℝ := if x % 2 = 0 then 1 else 4

private theorem one_le_w (x : ℕ) : 1 ≤ w x := by unfold w; split <;> norm_num
private theorem w_nonneg (x : ℕ) : 0 ≤ w x := le_trans zero_le_one (one_le_w x)
private theorem w_le_four (x : ℕ) : w x ≤ 4 := by unfold w; split <;> norm_num

theorem D_pos {j : ℕ} (hj : 2 ≤ j) : 0 < D j := by
  have hn : j ≠ 0 := by omega
  have hm : j ∈ j.divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors_self j hn⟩
  have hcard := Finset.card_pos.mpr ⟨j, hm⟩
  simpa only [D, Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr hn)] using hcard

private theorem branch_nonneg (j : ℕ) : 0 ≤ branch j := by
  unfold branch
  split <;> positivity

private def pre (j y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (j * y + y)).filter fun x => step j x = y

private def divisionCandidates (j y : ℕ) : Finset ℕ :=
  (j.divisors.erase 1).filter fun d => y % 2 = 0 → (j / d) % 2 = 1

private def addition (j y : ℕ) : Finset ℕ :=
  if j < y ∧ Nat.gcd j (y - j) = 1 then {y - j} else ∅

private theorem mem_pre_of_step {j x y : ℕ} (hj : 1 ≤ j) (hx : 0 < x) (h : step j x = y) :
    x ∈ pre j y := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨hx, ?_⟩, h⟩
  unfold step at h
  split at h
  · omega
  · let d := Nat.gcd j x
    have hd : d ∣ x := Nat.gcd_dvd_right _ _
    have hdj : d ∣ j := Nat.gcd_dvd_left _ _
    have he : y * d = x := by rw [← h]; exact Nat.div_mul_cancel hd
    have hle : d ≤ j := Nat.le_of_dvd (by omega) hdj
    calc
      x = y * d := he.symm
      _ ≤ y * j := Nat.mul_le_mul_left y hle
      _ = j * y := Nat.mul_comm _ _
      _ ≤ _ := Nat.le_add_right _ _

private theorem candidate_cover {j y : ℕ} (hj : 2 ≤ j) :
    pre j y ⊆ (divisionCandidates j y).image (· * y) ∪ addition j y := by
  intro x hx
  obtain ⟨hxrange, h⟩ := Finset.mem_filter.mp hx
  have hxp : 0 < x := (Finset.mem_Icc.mp hxrange).1
  unfold step at h
  split at h
  next hg =>
    apply Finset.mem_union_right
    have he : y - j = x := by omega
    simp [addition, show j < y by omega, he, hg]
  next hg =>
    apply Finset.mem_union_left
    let d := Nat.gcd j x
    have hd : d ∣ x := Nat.gcd_dvd_right _ _
    have hdj : d ∣ j := Nat.gcd_dvd_left _ _
    have he : d * y = x := by rw [← h, Nat.mul_comm d]; exact Nat.div_mul_cancel hd
    have hjd : d * (j / d) = j := by
      rw [Nat.mul_comm d]
      exact Nat.div_mul_cancel hdj
    have hdp : 0 < d := Nat.gcd_pos_of_pos_right j hxp
    have hcop : Nat.gcd (j / d) y = 1 := by
      have hmul := Nat.gcd_mul_left d (j / d) y
      rw [hjd, he] at hmul
      have h' : d * 1 = d * Nat.gcd (j / d) y := by simpa [d] using hmul
      exact (Nat.eq_of_mul_eq_mul_left hdp h').symm
    refine Finset.mem_image.mpr ⟨d, ?_, he⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_erase.mpr ⟨hg, Nat.mem_divisors.mpr ⟨hdj, by omega⟩⟩, ?_⟩
    intro hy
    have hn : ¬ 2 ∣ j / d := by
      intro hdiv
      have h₂ : 2 ∣ y := Nat.dvd_iff_mod_eq_zero.mpr hy
      have he₂ := Nat.dvd_gcd hdiv h₂
      rw [hcop] at he₂
      omega
    rw [Nat.dvd_iff_mod_eq_zero] at hn
    omega

private theorem addition_weight_le (j y : ℕ) : (∑ x ∈ addition j y, w x) ≤ 4 := by
  unfold addition
  split
  · simpa using w_le_four (y - j)
  · simp

private theorem addition_empty_of_even {j y : ℕ} (hj : j % 2 = 0) (hy : y % 2 = 0) :
    addition j y = ∅ := by
  unfold addition
  split
  next h =>
    have hp : (y - j) % 2 = 0 := by omega
    have hd := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr hj) (Nat.dvd_iff_mod_eq_zero.mpr hp)
    rw [h.2] at hd
    omega
  · rfl

private theorem w_mul_le (d y : ℕ) : w (d * y) ≤ w y := by
  by_cases hy : y % 2 = 0
  · have hd : (d * y) % 2 = 0 := by rw [Nat.mul_mod, hy]; simp
    simp [w, hd, hy]
  · simpa [w, hy] using w_le_four (d * y)

private theorem pre_weight_le_candidates {j y : ℕ} (hj : 2 ≤ j) :
    (∑ x ∈ pre j y, w x) ≤
      (∑ d ∈ divisionCandidates j y, w (d * y)) + ∑ x ∈ addition j y, w x := by
  calc
    _ ≤ ∑ x ∈ (divisionCandidates j y).image (· * y) ∪ addition j y, w x :=
      Finset.sum_le_sum_of_subset_of_nonneg (candidate_cover hj) fun x _ _ => w_nonneg x
    _ ≤ (∑ x ∈ (divisionCandidates j y).image (· * y), w x) + ∑ x ∈ addition j y, w x := by
      have h := Finset.sum_union_inter (s₁ := (divisionCandidates j y).image (· * y))
        (s₂ := addition j y) (f := w)
      have hnon : 0 ≤ ∑ x ∈ (divisionCandidates j y).image (· * y) ∩ addition j y, w x :=
        Finset.sum_nonneg fun x _ => w_nonneg x
      linarith
    _ ≤ _ := add_le_add (Finset.sum_image_le_of_nonneg fun x _ => w_nonneg x) le_rfl

private theorem universal_weight {j y : ℕ} (hj : 2 ≤ j) :
    (∑ x ∈ pre j y, w x) ≤ ((D j : ℝ) + 4) * w y := by
  have hc : (divisionCandidates j y).card ≤ D j := by
    unfold divisionCandidates D
    rw [← Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr (by omega : j ≠ 0))]
    exact Finset.card_filter_le _ _
  have hdiv : (∑ d ∈ divisionCandidates j y, w (d * y)) ≤ (D j : ℝ) * w y := by
    calc
      _ ≤ ∑ _d ∈ divisionCandidates j y, w y :=
        Finset.sum_le_sum fun _ _ => w_mul_le _ _
      _ = ((divisionCandidates j y).card : ℝ) * w y := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (w_nonneg y)
  have hadd : (∑ x ∈ addition j y, w x) ≤ 4 * w y :=
    (addition_weight_le j y).trans (by linarith [one_le_w y])
  calc
    _ ≤ _ := pre_weight_le_candidates hj
    _ ≤ (D j : ℝ) * w y + 4 * w y := add_le_add hdiv hadd
    _ = _ := by ring

private def oddDiv (j : ℕ) : Finset ℕ := j.divisors.filter fun d => d % 2 = 1
private def evenDiv (j : ℕ) : Finset ℕ := j.divisors.filter fun d => d % 2 = 0

private theorem divisor_card_split (j : ℕ) : (oddDiv j).card + (evenDiv j).card = j.divisors.card := by
  have he : j.divisors.filter (fun d => ¬ d % 2 = 1) = evenDiv j := by
    ext d
    have he : (¬ d % 2 = 1) ↔ d % 2 = 0 := by omega
    simp only [evenDiv, Finset.mem_filter, he]
  rw [← he]
  exact Finset.card_filter_add_card_filter_not _

private theorem even_card_ge_odd {j : ℕ} (hj : j % 2 = 0) :
    (oddDiv j).card ≤ (evenDiv j).card := by
  apply Finset.card_le_card_of_injOn (fun d => 2 * d)
  · intro d hd
    obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hd
    have hcop : Nat.Coprime 2 d :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    have hdvd := hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_iff_mod_eq_zero.mpr hj) (Nat.dvd_of_mem_divisors hm)
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdvd, Nat.ne_zero_of_mem_divisors hm⟩,
        by change (2 * d) % 2 = 0; omega⟩
  · intro a _ b _ hab
    change 2 * a = 2 * b at hab
    omega

private theorem even_card_ge_two {j : ℕ} (hj : j % 2 = 0) (hl : 4 ≤ j) :
    2 ≤ (evenDiv j).card := by
  have h₂ : 2 ∈ evenDiv j := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_iff_mod_eq_zero.mpr hj, by omega⟩, by decide⟩
  have hjm : j ∈ evenDiv j := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors_self j (by omega), hj⟩
  exact (Finset.one_lt_card.mpr ⟨2, h₂, j, hjm, by omega⟩)

private theorem odd_card_pos {j : ℕ} (hj : j ≠ 0) : 0 < (oddDiv j).card :=
  Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hj, by decide⟩⟩

private theorem division_even_bound {j y : ℕ} (hy : y % 2 = 0) :
    (divisionCandidates j y).card ≤ (oddDiv j).card := by
  apply Finset.card_le_card_of_injOn (fun d => j / d)
  · intro d hd
    obtain ⟨hm, h⟩ := Finset.mem_filter.mp hd
    have hmem := Finset.mem_of_mem_erase hm
    have hdiv := Nat.dvd_of_mem_divisors hmem
    have hdv : j / d ∣ j := ⟨d, (Nat.div_mul_cancel hdiv).symm⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdv, Nat.ne_zero_of_mem_divisors hmem⟩, h hy⟩
  · intro a ha b hb he
    have ha' := Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1
    have haD := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors ha')
    have hbD := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hb')
    change j / a = j / b at he
    rw [← he] at hbD
    have hz : 0 < j / a := Nat.div_pos (Nat.divisor_le ha') (Nat.pos_of_mem_divisors ha')
    exact Nat.eq_of_mul_eq_mul_left hz (haD.trans hbD.symm)

private theorem division_odd_weight {j y : ℕ} (hj : j ≠ 0) (hy : y % 2 ≠ 0) :
    (∑ d ∈ divisionCandidates j y, w (d * y)) =
      4 * ((oddDiv j).card - 1 : ℕ) + (evenDiv j).card := by
  have hy₁ : y % 2 = 1 := by omega
  have hp : divisionCandidates j y = j.divisors.erase 1 := by
    unfold divisionCandidates
    apply Finset.filter_true_of_mem
    simp [hy]
  have hw : ∀ d, w (d * y) = w d := by
    intro d
    have he : (d * y) % 2 = d % 2 := by rw [Nat.mul_mod, hy₁, mul_one, Nat.mod_mod]
    simp only [w, he]
  have hEq : (oddDiv j).card - 1 = ((oddDiv j).erase 1).card := by
    rw [Finset.card_erase_of_mem]
    exact Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hj, by decide⟩
  have hO : (j.divisors.erase 1).filter (fun d => d % 2 = 1) = (oddDiv j).erase 1 := by
    ext d
    simp [oddDiv, and_left_comm, and_assoc]
  have hE : (j.divisors.erase 1).filter (fun d => ¬ d % 2 = 1) = evenDiv j := by
    ext d
    simp only [evenDiv, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hd⟩, hp⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, hp⟩
      exact ⟨⟨by omega, hd⟩, by omega⟩
  rw [hp, hEq]
  simp_rw [hw]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun d => d % 2 = 1), hO, hE]
  have hOdd : (∑ d ∈ (oddDiv j).erase 1, w d) =
      4 * (((oddDiv j).erase 1).card : ℝ) := by
    calc
      _ = ∑ _d ∈ (oddDiv j).erase 1, (4 : ℝ) := by
        apply Finset.sum_congr rfl
        intro d hd
        have ht := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hd)).2
        unfold w
        aesop
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hEven : (∑ d ∈ evenDiv j, w d) = ((evenDiv j).card : ℝ) := by
    calc
      _ = ∑ _d ∈ evenDiv j, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro d hd
        simp [w, (Finset.mem_filter.mp hd).2]
      _ = _ := by simp
  rw [hOdd, hEven]

private theorem even_weight {j y : ℕ} (hj : j % 2 = 0) (hl : 4 ≤ j) :
    (∑ x ∈ pre j y, w x) ≤ (5 / 6 : ℝ) * D j * w y := by
  have h₀ : j ≠ 0 := by omega
  have hsplit := divisor_card_split j
  have hE₁ := even_card_ge_odd hj
  have hE₂ := even_card_ge_two hj hl
  have hO := odd_card_pos h₀
  have hD : D j + 1 = (oddDiv j).card + (evenDiv j).card := by unfold D; omega
  have hI₁ : (4 : ℝ) * (oddDiv j).card + (evenDiv j).card ≤ (5 / 6 : ℝ) * D j * 4 := by
    have hb : 24 * (oddDiv j).card + 6 * (evenDiv j).card ≤ 20 * D j := by omega
    have hcast : (24 : ℝ) * (oddDiv j).card + 6 * (evenDiv j).card ≤ 20 * D j := by exact_mod_cast hb
    linarith
  have hI₂ : ((oddDiv j).card : ℝ) ≤ (5 / 6 : ℝ) * D j := by
    have hb : 6 * (oddDiv j).card ≤ 5 * D j := by omega
    have hcast : (6 : ℝ) * (oddDiv j).card ≤ 5 * D j := by exact_mod_cast hb
    linarith
  have hpre := pre_weight_le_candidates (show 2 ≤ j by omega) (y := y)
  by_cases hy : y % 2 = 0
  · have hwt : (∑ d ∈ divisionCandidates j y, w (d * y)) = ((divisionCandidates j y).card : ℝ) := by
      calc
        _ = ∑ _d ∈ divisionCandidates j y, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro d _
          have he : (d * y) % 2 = 0 := by rw [Nat.mul_mod, hy]; simp
          simp [w, he]
        _ = _ := by simp
    rw [hwt, addition_empty_of_even hj hy, Finset.sum_empty, add_zero] at hpre
    simpa [w, hy] using hpre.trans
      ((show ((divisionCandidates j y).card : ℝ) ≤ (oddDiv j).card by
        exact_mod_cast division_even_bound (j := j) hy).trans hI₂)
  · rw [division_odd_weight h₀ hy] at hpre
    have hcard : (1 : ℕ) ≤ (oddDiv j).card := by omega
    have ht := addition_weight_le j y
    rw [Nat.cast_sub hcard, Nat.cast_one] at hpre
    rw [show w y = 4 from if_neg hy]
    linarith

private theorem pre_weight_bound {j y : ℕ} (hj : 2 ≤ j) :
    (∑ x ∈ pre j y, w x) ≤ branch j * w y := by
  unfold branch
  split
  next h => exact even_weight h.1 h.2
  next _ => exact universal_weight hj

end A398786Proof

namespace A398786Proof

private def reverse (n : ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | k + 1 => (reverse n k).biUnion (pre (n - k))

private theorem b_pos {x : ℕ} (hx : 0 < x) (k : ℕ) : 0 < b x k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact hx
    | succ k =>
      cases k with
      | zero => exact hx
      | succ k =>
        rw [b]
        let z := b x (k + 1)
        have hz : 0 < z := ih _ (by omega)
        unfold step
        split
        · omega
        · apply Nat.div_pos
          exact Nat.le_of_dvd hz (Nat.gcd_dvd_right _ _)
          exact Nat.gcd_pos_of_pos_right _ hz

private theorem b_step {j x : ℕ} (hj : 2 ≤ j) :
    b x j = step j (b x (j - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 2 k]
  change step (k + 2) (b x (k + 1)) = step (k + 2) (b x (k + 2 - 1))
  rw [show k + 2 - 1 = k + 1 by omega]

private theorem b_mem_reverse {x n k : ℕ} (hx : 0 < x) (h : b x n = 1) (hk : k < n) :
    b x (n - k) ∈ reverse n k := by
  induction k with
  | zero => simp [reverse, h]
  | succ k ih =>
    have hj : 2 ≤ n - k := by omega
    have he : n - k - 1 = n - (k + 1) := by omega
    refine Finset.mem_biUnion.mpr ⟨b x (n - k), ih (by omega), ?_⟩
    apply mem_pre_of_step (by omega) (b_pos hx _)
    rw [← he, ← b_step hj]

private theorem weight_reverse (n k : ℕ) (hk : k < n) :
    (∑ x ∈ reverse n k, w x) ≤ 4 * ∏ j ∈ Finset.Icc (n - k + 1) n, branch j := by
  induction k with
  | zero => simp [reverse, w]
  | succ k ih =>
    have hks : k < n := by omega
    have hnl : 2 ≤ n - k := by omega
    have hf : Set.PairwiseDisjoint (↑(reverse n k) : Set ℕ) (pre (n - k)) := by
      intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      exact hab ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hx').2)
    have hrec : (∑ x ∈ reverse n (k + 1), w x) ≤ branch (n - k) * ∑ x ∈ reverse n k, w x := by
      rw [reverse, Finset.sum_biUnion hf, Finset.mul_sum]
      exact Finset.sum_le_sum fun _ _ => pre_weight_bound hnl
    have hib := mul_le_mul_of_nonneg_left (ih hks) (branch_nonneg (n - k))
    have hs : n - (k + 1) + 1 = n - k := by omega
    have hins : insert (n - k) (Finset.Icc (n - k + 1) n) = Finset.Icc (n - k) n := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnmem : n - k ∉ Finset.Icc (n - k + 1) n := by simp
    rw [hs, ← hins, Finset.prod_insert hnmem]
    exact hrec.trans (by simpa only [mul_left_comm] using hib)

theorem a_le_branch_product (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) ≤ 4 * ∏ j ∈ Finset.Icc 2 n, branch j := by
  let S := reverse n (n - 1)
  have hsub : {m : ℕ | 1 ≤ m ∧ Hits m n} ⊆ (S : Set ℕ) := by
    intro m hm
    obtain ⟨hm, ht, _⟩ := hm
    have hmem := b_mem_reverse (x := m) (k := n - 1) hm ht (by omega)
    simpa [S, show n - (n - 1) = 1 by omega, b] using hmem
  have hcard : a n ≤ S.card := by
    unfold a
    exact (Set.ncard_le_ncard hsub (Finset.finite_toSet S)).trans_eq (by simp)
  calc
    (a n : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
    _ = ∑ _x ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ S, w x := Finset.sum_le_sum fun x _ => one_le_w x
    _ ≤ _ := by
      simpa only [S, show n - (n - 1) + 1 = 2 by omega] using
        weight_reverse n (n - 1) (by omega)

end A398786Proof

namespace A398786Proof

private theorem count_multiples (n d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 n).filter (fun j => d ∣ j)).card = n / d := by
  have he : (Finset.Icc 1 n).filter (fun j => d ∣ j) =
      (Finset.Icc 1 (n / d)).image (fun j => d * j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx', k, rfl⟩ := Finset.mem_filter.mp hx
      obtain ⟨hp, hl⟩ := Finset.mem_Icc.mp hx'
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra! hz
        have e : k = 0 := by omega
        simp [e] at hp
      · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hl)
    · intro hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ⟨k, rfl⟩⟩
      · exact Nat.mul_pos hd hk₁
      · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hk₂
  rw [he, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h)]
  simp

private def primeInd (p j : ℕ) : ℝ := if p ∣ j then 1 else 0

private theorem sum_primeInd (n p : ℕ) (hp : 0 < p) (hn : p ∣ n) :
    (∑ j ∈ Finset.Icc 1 n, primeInd p j) = (n : ℝ) / p := by
  unfold primeInd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, count_multiples n p hp]
  apply (eq_div_iff (by exact_mod_cast hp.ne')).mpr
  exact_mod_cast Nat.div_mul_cancel hn

private def countPrimes (S : Finset Nat.Primes) (j : ℕ) : ℝ :=
  ∑ p ∈ S, primeInd p.val j

private noncomputable def primeMean (S : Finset Nat.Primes) : ℝ :=
  ∑ p ∈ S, (1 : ℝ) / (p.val : ℝ)

private theorem sum_countPrimes (n : ℕ) (S : Finset Nat.Primes)
    (h : ∀ p ∈ S, p.val ∣ n) :
    (∑ j ∈ Finset.Icc 1 n, countPrimes S j) = (n : ℝ) * primeMean S := by
  unfold countPrimes primeMean
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [sum_primeInd n p.val p.property.pos (h p hp)]
  ring

private theorem sum_pair_bound (n : ℕ) (p q : Nat.Primes)
    (hp : p.val ∣ n) (hq : q.val ∣ n) :
    (∑ j ∈ Finset.Icc 1 n, primeInd p.val j * primeInd q.val j) ≤
      (n : ℝ) * (((1 : ℝ) / p.val) * ((1 : ℝ) / q.val)) +
        if q = p then (n : ℝ) * ((1 : ℝ) / p.val) else 0 := by
  classical
  by_cases he : q = p
  · subst q
    have hsq (j : ℕ) : primeInd p.val j * primeInd p.val j = primeInd p.val j := by
      unfold primeInd
      split <;> norm_num
    simp only [hsq, if_true]
    rw [sum_primeInd n p.val p.property.pos hp]
    have hnon : 0 ≤ (n : ℝ) * (1 / p.val * (1 / p.val)) := by positivity
    calc
      (n : ℝ) / p.val = (n : ℝ) * (1 / (p.val : ℝ)) := by ring
      _ ≤ _ := le_add_of_nonneg_left hnon
  · have hep : p.val ≠ q.val := fun hh => he (Subtype.ext hh.symm)
    have hc : p.val.Coprime q.val := (Nat.coprime_primes p.property q.property).mpr hep
    have hdiv := hc.mul_dvd_of_dvd_of_dvd hp hq
    have hind (j : ℕ) :
        primeInd p.val j * primeInd q.val j = primeInd (p.val * q.val) j := by
      have hiff : p.val * q.val ∣ j ↔ p.val ∣ j ∧ q.val ∣ j :=
        ⟨fun hj => ⟨(dvd_mul_right _ _).trans hj, (dvd_mul_left _ _).trans hj⟩,
         fun hj => hc.mul_dvd_of_dvd_of_dvd hj.1 hj.2⟩
      by_cases h₁ : p.val ∣ j <;> by_cases h₂ : q.val ∣ j <;> simp [primeInd, hiff, h₁, h₂]
    simp only [hind, he, if_false, add_zero]
    rw [sum_primeInd n (p.val * q.val) (Nat.mul_pos p.property.pos q.property.pos) hdiv, Nat.cast_mul]
    ring_nf
    exact le_rfl

private theorem sum_square_bound (n : ℕ) (S : Finset Nat.Primes)
    (h : ∀ p ∈ S, p.val ∣ n) :
    (∑ j ∈ Finset.Icc 1 n, (countPrimes S j) ^ 2) ≤
      (n : ℝ) * (primeMean S) ^ 2 + (n : ℝ) * primeMean S := by
  classical
  let R : Nat.Primes → ℝ := fun p => 1 / (p.val : ℝ)
  calc
    _ = ∑ p ∈ S, ∑ q ∈ S, ∑ j ∈ Finset.Icc 1 n, primeInd p.val j * primeInd q.val j := by
      simp_rw [countPrimes, pow_two, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, ((n : ℝ) * (R p * R q) +
          if q = p then (n : ℝ) * R p else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q hq
      exact sum_pair_bound n p q (h p hp) (h q hq)
    _ = _ := by
      have hrow (p : Nat.Primes) (hp : p ∈ S) :
          (∑ q ∈ S, ((n : ℝ) * (R p * R q) +
            if q = p then (n : ℝ) * R p else 0)) =
            (n : ℝ) * (R p * primeMean S) + (n : ℝ) * R p := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_ite_eq', if_pos hp]
        rfl
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.mul_sum]
      change (n : ℝ) * (primeMean S * primeMean S) + (n : ℝ) * primeMean S = _
      rw [pow_two]

private theorem variance_bound (n : ℕ) (S : Finset Nat.Primes)
    (h : ∀ p ∈ S, p.val ∣ n) :
    (∑ j ∈ Finset.Icc 1 n, (countPrimes S j - primeMean S) ^ 2) ≤ (n : ℝ) * primeMean S := by
  let μ := primeMean S
  change (∑ j ∈ Finset.Icc 1 n, (countPrimes S j - μ) ^ 2) ≤ (n : ℝ) * μ
  have hlin : (∑ j ∈ Finset.Icc 1 n, countPrimes S j) = n * μ := sum_countPrimes n S h
  have hsq : (∑ j ∈ Finset.Icc 1 n, (countPrimes S j) ^ 2) ≤
      (n : ℝ) * μ ^ 2 + n * μ := sum_square_bound n S h
  calc
    _ = (∑ j ∈ Finset.Icc 1 n, (countPrimes S j) ^ 2) - (2 * μ) * ((n : ℝ) * μ) +
        n * μ ^ 2 := by
      simp_rw [show ∀ x : ℝ, (x - μ) ^ 2 = x ^ 2 - (2 * μ) * x + μ ^ 2 by intro x; ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hlin,
        Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ ((n : ℝ) * μ ^ 2 + n * μ) - (2 * μ) * ((n : ℝ) * μ) + n * μ ^ 2 := by gcongr
    _ = _ := by ring

private theorem countPrimes_le_D (S : Finset Nat.Primes) {j : ℕ} (hj : 2 ≤ j) :
    countPrimes S j ≤ D j := by
  let T := S.filter fun p : Nat.Primes => p.val ∣ j
  have hcard : T.card ≤ D j := by
    unfold D
    rw [← Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr (by omega : j ≠ 0))]
    apply Finset.card_le_card_of_injOn (fun p : Nat.Primes => p.val)
    · intro p hp
      exact Finset.mem_erase.mpr ⟨p.property.ne_one,
        Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hp).2, by omega⟩⟩
    · intro p _ q _ he
      exact Subtype.ext he
  unfold countPrimes primeInd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hcard

private theorem prime_reciprocals_arbitrarily_large (M : ℝ) :
    ∃ S : Finset Nat.Primes, M ≤ primeMean S := by
  classical
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  exact summable_of_sum_le (c := M) (fun _ => by positivity) (fun S => (h S).le)

private theorem reciprocal_sum_of_large_mean (S : Finset Nat.Primes)
    {T : ℝ} (hT : 0 < T) (hμ : 8*T ≤ primeMean S) (n : ℕ)
    (hdiv : ∀ p ∈ S, p.val ∣ n) :
    (∑ j ∈ Finset.Icc 2 n, (1 : ℝ) / (D j : ℝ)) ≤
      (n : ℝ) / T + (n : ℝ)/(2*T) := by
  classical
  let μ := primeMean S
  let I := Finset.Icc 2 n
  let B := I.filter fun j => countPrimes S j < T
  have hμT : 8*T ≤ μ := hμ
  have hVariance := variance_bound n S hdiv
  have hB : (B.card : ℝ) ≤ (n : ℝ)/(2*T) := by
    have hv : (B.card : ℝ) * (μ / 2) ^ 2 ≤ (n : ℝ) * μ := by
      calc
        _ = ∑ _j ∈ B, (μ / 2) ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ ∑ j ∈ B, (countPrimes S j - μ) ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          have hb := (Finset.mem_filter.mp hj).2
          have hhalf : 0 ≤ μ / 2 := by linarith
          have hgap : μ / 2 ≤ μ - countPrimes S j := by linarith
          have hdiff := (sq_le_sq₀ hhalf (hhalf.trans hgap)).2 hgap
          calc
            _ ≤ _ := hdiff
            _ = _ := by ring
        _ ≤ ∑ j ∈ Finset.Icc 1 n, (countPrimes S j - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (by
            intro j hj
            have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
            exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩) (fun _ _ _ => sq_nonneg _)
        _ ≤ _ := hVariance
    have hμp : 0 < μ := by dsimp [μ]; linarith
    have hsq : (2*T) * μ ≤ (μ / 2) ^ 2 := by
      calc
        _ ≤ (μ / 4) * μ := mul_le_mul_of_nonneg_right (by dsimp [μ]; linarith) hμp.le
        _ = _ := by ring
    have hh := (mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ B.card by positivity)).trans hv
    have hcancel : ((B.card : ℝ) * (2*T)) * μ ≤ (n : ℝ) * μ := by
      simpa only [mul_assoc] using hh
    exact (le_div_iff₀ (by positivity)).mpr (le_of_mul_le_mul_right hcancel hμp)
  have hrecip (j : ℕ) (hj : j ∈ I) :
      (1 : ℝ) / (D j : ℝ) ≤ 1 / T + if countPrimes S j < T then 1 else 0 := by
    have hj2 := (Finset.mem_Icc.mp hj).1
    have hD : (1 : ℝ) ≤ D j := by exact_mod_cast D_pos hj2
    split
    · have ht := one_div_le_one_div_of_le zero_lt_one hD
      have hT' : 0 ≤ 1 / T := by positivity
      linarith
    next h =>
      have hD' : T ≤ D j := (le_of_not_gt h).trans (countPrimes_le_D S hj2)
      simpa only [add_zero] using one_div_le_one_div_of_le hT hD'
  have hcard : ((I.card : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (show I.card ≤ n by dsimp [I]; rw [Nat.card_Icc]; omega)
  calc
    _ ≤ ∑ j ∈ I, ((1 : ℝ) / T + if countPrimes S j < T then 1 else 0) :=
      Finset.sum_le_sum hrecip
    _ = (I.card : ℝ) / T + (B.card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter]
      simp [B, div_eq_mul_inv]
    _ ≤ _ := add_le_add ((div_le_div_iff_of_pos_right hT).2 hcard) hB

/-- The mean reciprocal of one fewer than the divisor count tends to zero,
in the form needed for an exponential upper bound. -/
theorem eventually_reciprocal_sum_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∑ j ∈ Finset.Icc 2 n, (1 : ℝ) / (D j : ℝ)) ≤ ε * (n : ℝ) := by
  classical
  let T := 3 / ε
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨S, hS⟩ := prime_reciprocals_arbitrarily_large (8*T)
  let P := ∏ p ∈ S, p.val
  have hP : 0 < P := Finset.prod_pos fun p _ => p.property.pos
  refine Filter.eventually_atTop.2 ⟨2*P, ?_⟩
  intro n hn
  let N := P * (n/P+1)
  have eq : N = (n/P)*P + P := by dsimp [N]; ring
  have hN₁ : n ≤ N := by
    rw [eq, mul_comm (n/P) P]
    have h := Nat.mod_add_div n P
    have h' := Nat.mod_lt n hP
    omega
  have hN₂ : N ≤ n+P := by
    rw [eq, mul_comm (n/P) P]
    have h := Nat.mod_add_div n P
    omega
  have hpad : 2 * (N : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast (show 2*N ≤ 3*n by omega)
  have hdiv (p : Nat.Primes) (hp : p ∈ S) : p.val ∣ N :=
    (Finset.dvd_prod_of_mem (fun p : Nat.Primes => p.val) hp).trans (dvd_mul_right _ _)
  calc
    _ ≤ ∑ j ∈ Finset.Icc 2 N, (1 : ℝ) / (D j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc le_rfl hN₁) (fun _ _ _ => by positivity)
    _ ≤ (N : ℝ)/T + (N : ℝ)/(2*T) := reciprocal_sum_of_large_mean S hT hS N hdiv
    _ = ε*((N : ℝ)/2) := by dsimp [T]; field_simp [hε.ne']; ring
    _ ≤ ε*(n : ℝ) := by gcongr; linarith

private noncomputable def decayLog (j : ℕ) : ℝ :=
  if j % 2 = 0 ∧ 4 ≤ j then Real.log (6/5) else 0

private theorem bound_by_exp_log {j : ℕ} (hj : 2 ≤ j) :
    branch j ≤ (D j : ℝ) * Real.exp (4 / (D j : ℝ) - decayLog j) := by
  have hp : (0 : ℝ) < D j := by exact_mod_cast D_pos hj
  have h₀ : 0 ≤ (4 : ℝ) / (D j : ℝ) := by positivity
  unfold branch decayLog
  by_cases h : j % 2 = 0 ∧ 4 ≤ j
  · simp only [if_pos h]
    have he : (5/6 : ℝ) ≤ Real.exp (4 / (D j : ℝ) - Real.log (6/5)) := by
      calc
        _ = Real.exp (-Real.log (6/5)) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    rw [mul_comm (5/6 : ℝ)]
    exact mul_le_mul_of_nonneg_left he hp.le
  · simp only [if_neg h, sub_zero]
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((4 : ℝ) / D j)) hp.le
    rwa [mul_add, mul_one, mul_div_cancel₀ _ hp.ne', add_comm] at hm

private theorem sum_decayLog_ge {n : ℕ} (hn : 2 ≤ n) :
    Real.log (6/5) * ((n : ℝ) / 2 - 2) ≤ ∑ j ∈ Finset.Icc 2 n, decayLog j := by
  let E := (Finset.Icc 2 n).filter fun j => j % 2 = 0 ∧ 4 ≤ j
  have hE : insert 2 E = (Finset.Icc 1 n).filter (fun j => 2 ∣ j) := by
    ext j
    simp only [E, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_iff_mod_eq_zero]
    omega
  have h₂ : 2 ∉ E := by simp [E]
  have hcard : E.card + 1 = n / 2 := by
    rw [← Finset.card_insert_of_notMem h₂, hE, count_multiples n 2 (by decide)]
  have hreal : ((E.card : ℕ) : ℝ) + 1 = ((n/2 : ℕ) : ℝ) := by exact_mod_cast hcard
  have hfloor : (n:ℝ) ≤ 2 * ((n/2:ℕ):ℝ) + 1 := by
    exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  unfold decayLog
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change _ ≤ (E.card : ℝ) * Real.log (6/5)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 6/5))

/-- Every exponential rate smaller than half of log(6/5) bounds the
normalized count eventually. -/
theorem rate_below_half_log_six_fifths {c : ℝ} (hc : c < Real.log (6/5)/2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (a n : ℝ) ≤ 4 * Real.exp (-c * (n : ℝ)) *
        (∏ j ∈ Finset.Icc 2 n, (D j : ℝ)) := by
  let δ := Real.log (6/5)
  let ε := (δ/2-c)/8
  have hε : 0 < ε := by dsimp [ε, δ]; linarith
  obtain ⟨K, hK⟩ := exists_nat_ge (δ/(2*ε))
  filter_upwards [eventually_reciprocal_sum_le hε,
    Filter.eventually_ge_atTop (max K 2)] with n hmean hn
  let I := Finset.Icc 2 n
  let P := ∏ j ∈ I, (D j : ℝ)
  let F : ℕ → ℝ := fun j => 4 / (D j : ℝ) - decayLog j
  have hP : 0 ≤ P := Finset.prod_nonneg fun j hj => by positivity
  have hmul : ∏ j ∈ I, branch j ≤ P * Real.exp (∑ j ∈ I, F j) := by
    calc
      _ ≤ ∏ j ∈ I, (D j : ℝ) * Real.exp (F j) := by
        apply Finset.prod_le_prod
        · intro j _
          exact branch_nonneg j
        · intro j hj
          exact bound_by_exp_log (Finset.mem_Icc.mp hj).1
      _ = _ := by rw [Finset.prod_mul_distrib, Real.exp_sum]
  have hsum : (∑ j ∈ I, F j) ≤ -c*(n : ℝ) := by
    have hnK : (K : ℝ) ≤ n := by exact_mod_cast (le_max_left K 2).trans hn
    have he := (div_le_iff₀ (by positivity : 0 < 2*ε)).mp (hK.trans hnK)
    have hlarge : 2*δ ≤ 4*ε*(n : ℝ) := by linarith
    have hd := sum_decayLog_ge (show 2 ≤ n by omega)
    change δ * ((n:ℝ)/2-2) ≤ _ at hd
    simp only [I, F, Finset.sum_sub_distrib]
    simp_rw [show ∀ j, (4 : ℝ) / (D j : ℝ) = 4 * (1 / (D j : ℝ)) by intro j; ring]
    rw [← Finset.mul_sum]
    have hεeq : 8*ε = δ/2-c := by dsimp [ε]; ring
    have hεn := congrArg (fun x : ℝ => x*(n:ℝ)) hεeq
    nlinarith
  calc
    (a n : ℝ) ≤ 4 * (∏ j ∈ I, branch j) := a_le_branch_product n (by omega)
    _ ≤ 4 * (P * Real.exp (∑ j ∈ I, F j)) := mul_le_mul_of_nonneg_left hmul (by norm_num)
    _ ≤ 4 * (P * Real.exp (-c*(n:ℝ))) := by gcongr
    _ = _ := by dsimp [P, I]; ring


theorem eventually_small_reciprocal_sum :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∑ j ∈ Finset.Icc 2 n, (1 : ℝ) / (D j : ℝ)) ≤ 9 * (n : ℝ) / 512 := by
  filter_upwards [eventually_reciprocal_sum_le (ε := 9/512) (by norm_num)] with n hn
  exact hn.trans_eq (by ring)

theorem quantitative_falloff :
    ∀ᶠ n : ℕ in Filter.atTop,
      (a n : ℝ) ≤ 4 * Real.exp (-(n : ℝ) / 128) *
        (∏ j ∈ Finset.Icc 2 n, (D j : ℝ)) := by
  have hb := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (6/5)⁻¹)
  rw [Real.log_inv] at hb
  have h : (1/128:ℝ) < Real.log (6/5)/2 := by norm_num at hb; linarith
  filter_upwards [rate_below_half_log_six_fifths h] with n hn
  rw [show -(n : ℝ)/128 = -(1/128:ℝ)*(n:ℝ) by ring]
  exact hn

theorem eventually_strictly_below_product :
    ∀ᶠ n : ℕ in Filter.atTop, a n < ∏ j ∈ Finset.Icc 2 n, D j := by
  filter_upwards [quantitative_falloff, Filter.eventually_ge_atTop (512 : ℕ)] with n hb hn
  have hP : 0 < ∏ j ∈ Finset.Icc 2 n, (D j : ℝ) :=
    Finset.prod_pos fun j hj => by exact_mod_cast D_pos (Finset.mem_Icc.mp hj).1
  have hdecay : 4 * Real.exp (-(n:ℝ)/128) < 1 := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), one_mul]
    have hnr : (512 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.add_one_le_exp ((n:ℝ)/128)]
  have h := hb.trans_lt (mul_lt_of_lt_one_left hP hdecay)
  exact_mod_cast h


/-- The normalized hit count tends to zero. -/
theorem tendsto_ratio_zero :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) /
      (∏ j ∈ Finset.Icc 2 n, (D j : ℝ))) Filter.atTop (nhds 0) := by
  apply squeeze_zero' (g := fun n : ℕ => 4 * Real.exp (-(n : ℝ) / 128))
  · exact Filter.Eventually.of_forall fun n => by positivity
  · filter_upwards [quantitative_falloff] with n h
    have hp : 0 < ∏ j ∈ Finset.Icc 2 n, (D j : ℝ) :=
      Finset.prod_pos fun j hj => by exact_mod_cast D_pos (Finset.mem_Icc.mp hj).1
    exact (div_le_iff₀ hp).mpr h
  · have harg : Filter.Tendsto (fun n : ℕ => -(n : ℝ) / 128) Filter.atTop Filter.atBot := by
      have htop := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
        (by norm_num : 0 < (128 : ℝ)⁻¹)
      simpa only [Function.comp_def, neg_div, div_eq_mul_inv, neg_mul] using
        Filter.tendsto_neg_atTop_atBot.comp htop
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul 4


end A398786Proof

#print axioms A398786Proof.eventually_reciprocal_sum_le
#print axioms A398786Proof.rate_below_half_log_six_fifths
#print axioms A398786Proof.quantitative_falloff
#print axioms A398786Proof.eventually_strictly_below_product
#print axioms A398786Proof.tendsto_ratio_zero

/-!
For each prime p between sqrt(n) and n/2, the reverse step at its largest
multiple up to n has two choices. Choosing them independently gives distinct
starts whose first visit to 1 is at step n.
-/

open Finset
open OMA.S_oeis_a398786

namespace A398786Lower

/-- Primes that have a proper positive cofactor at their last multiple up to n
and cannot share this multiple with another selected prime. -/
def selectablePrimes (n : ℕ) : Finset ℕ :=
  (Nat.primesLE (n / 2)).filter (fun p => n.sqrt < p)

private def lastMultiple (n p : ℕ) : ℕ := p * (n / p)

private theorem facts_of_selectable {n p : ℕ} (hp : p ∈ selectablePrimes n) :
    p.Prime ∧ n.sqrt < p ∧ 2 ≤ n / p := by
  obtain ⟨hp', hlow⟩ := Finset.mem_filter.mp hp
  obtain ⟨hhi, hprime⟩ := Nat.mem_primesLE.mp hp'
  refine ⟨hprime, hlow, (Nat.le_div_iff_mul_le hprime.pos).2 ?_⟩
  simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by decide : 0 < 2)).1 hhi

private theorem lastMultiple_mem {n p : ℕ} (hp : p ∈ selectablePrimes n) :
    lastMultiple n p ∈ Finset.Icc 2 n := by
  obtain ⟨hprime, _, ht⟩ := facts_of_selectable hp
  exact Finset.mem_Icc.mpr
    ⟨ht.trans (Nat.le_mul_of_pos_left _ hprime.pos),
      by simpa only [lastMultiple, Nat.mul_comm] using Nat.div_mul_le_self n p⟩

private theorem lastMultiple_inj (n : ℕ) :
    Set.InjOn (lastMultiple n) (↑(selectablePrimes n) : Set ℕ) := by
  intro p hp q hq he
  obtain ⟨hp', hps, _⟩ := facts_of_selectable hp
  obtain ⟨hq', hqs, _⟩ := facts_of_selectable hq
  by_contra hn
  have hc := (Nat.coprime_primes hp' hq').2 hn
  have hpdiv : p ∣ lastMultiple n p := Nat.dvd_mul_right _ _
  have hqdiv : q ∣ lastMultiple n p := he ▸ Nat.dvd_mul_right q (n / q)
  have hpos : 0 < lastMultiple n p := by
    have := (Finset.mem_Icc.mp (lastMultiple_mem hp)).1
    omega
  have hle : p * q ≤ n := (Nat.le_of_dvd hpos (hc.mul_dvd_of_dvd_of_dvd hpdiv hqdiv)).trans
    (Finset.mem_Icc.mp (lastMultiple_mem hp)).2
  have hlarge : n.sqrt.succ ^ 2 ≤ p * q := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact (not_le_of_gt (Nat.lt_succ_sqrt' n)) (hlarge.trans hle)

private theorem not_dvd_later {n p j : ℕ} (hp : p.Prime)
    (hj : lastMultiple n p < j) (hjn : j ≤ n) : ¬ p ∣ j := by
  rintro ⟨k, rfl⟩
  have hk : k ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).2 (by simpa [Nat.mul_comm] using hjn)
  exact (not_le_of_gt hj) (Nat.mul_le_mul_left p hk)

private def choicesAt (n : ℕ) (U : Finset ℕ) (j : ℕ) : Finset ℕ :=
  U.filter fun p => lastMultiple n p = j

private theorem choicesAt_cases {n : ℕ} {U : Finset ℕ} (hU : U ⊆ selectablePrimes n)
    (j : ℕ) : choicesAt n U j = ∅ ∨
      ∃ p ∈ U, lastMultiple n p = j ∧ choicesAt n U j = {p} := by
  rcases (choicesAt n U j).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · exact Or.inl h
  · obtain ⟨hpU, hpj⟩ := Finset.mem_filter.mp hp
    refine Or.inr ⟨p, hpU, hpj, Finset.eq_singleton_iff_unique_mem.2 ⟨hp, ?_⟩⟩
    intro q hq
    obtain ⟨hqU, hqj⟩ := Finset.mem_filter.mp hq
    exact lastMultiple_inj n (hU hqU) (hU hpU) (hqj.trans hpj.symm)

private def multiplier (n : ℕ) (U : Finset ℕ) (j : ℕ) : ℕ :=
  j / (∏ p ∈ choicesAt n U j, p)

private theorem multiplier_split {n : ℕ} {U : Finset ℕ} (hU : U ⊆ selectablePrimes n)
    (j : ℕ) : multiplier n U j * (∏ p ∈ choicesAt n U j, p) = j := by
  rcases choicesAt_cases hU j with h | ⟨p, _, hpj, h⟩
  · simp [multiplier, h]
  · have hd : p ∣ j := hpj ▸ Nat.dvd_mul_right p (n / p)
    simpa [multiplier, h] using Nat.div_mul_cancel hd

private theorem multiplier_ge_two {n : ℕ} {U : Finset ℕ} (hU : U ⊆ selectablePrimes n)
    {j : ℕ} (hj : 2 ≤ j) : 2 ≤ multiplier n U j := by
  rcases choicesAt_cases hU j with h | ⟨p, hpU, hpj, h⟩
  · simpa [multiplier, h] using hj
  · obtain ⟨hp, _, hq⟩ := facts_of_selectable (hU hpU)
    rw [multiplier, h, prod_singleton, ← hpj, lastMultiple, Nat.mul_div_cancel_left _ hp.pos]
    exact hq

private def state (n : ℕ) (U : Finset ℕ) (k : ℕ) : ℕ :=
  ∏ j ∈ Finset.Ioc k n, multiplier n U j

private theorem state_pos {n : ℕ} {U : Finset ℕ} (hU : U ⊆ selectablePrimes n)
    {k : ℕ} (hk : 1 ≤ k) : 0 < state n U k :=
  prod_pos fun j hj => by
    have h := (Finset.mem_Ioc.mp hj).1
    have := multiplier_ge_two hU (show 2 ≤ j by omega)
    omega

private theorem state_pred (n : ℕ) (U : Finset ℕ) {j : ℕ} (hj : j ∈ Finset.Icc 2 n) :
    state n U (j - 1) = multiplier n U j * state n U j := by
  obtain ⟨hj₂, hjn⟩ := Finset.mem_Icc.mp hj
  have he : Finset.Ioc (j-1) n = insert j (Finset.Ioc j n) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  unfold state
  rw [he, prod_insert]
  simp

private theorem gcd_state {n : ℕ} {U : Finset ℕ} (hU : U ⊆ selectablePrimes n)
    (j : ℕ) :
    j.gcd (multiplier n U j * state n U j) = multiplier n U j := by
  rcases choicesAt_cases hU j with hempty | ⟨p, hpU, hpj, hpone⟩
  · have hm : multiplier n U j = j := by simp [multiplier, hempty]
    rw [hm]
    exact Nat.gcd_eq_left_iff_dvd.mpr (Nat.dvd_mul_right j (state n U j))
  · have hp := (facts_of_selectable (hU hpU)).1
    have hsplit : multiplier n U j * p = j := by
      simpa only [hpone, prod_singleton] using multiplier_split hU j
    have hnodvd : ¬ p ∣ state n U j := hp.prime.not_dvd_finsetProd fun i hi hd => by
      obtain ⟨hlt, hle⟩ := Finset.mem_Ioc.mp hi
      have hdi : multiplier n U i ∣ i := ⟨_, (multiplier_split hU i).symm⟩
      exact not_dvd_later hp (by simpa only [hpj] using hlt) hle (hd.trans hdi)
    calc
      _ = (multiplier n U j * p).gcd (multiplier n U j * state n U j) :=
        congrArg (fun k => k.gcd (multiplier n U j * state n U j)) hsplit.symm
      _ = _ := by
        rw [Nat.gcd_mul_left, (hp.coprime_iff_not_dvd.mpr hnodvd).gcd_eq_one, mul_one]

private theorem reverse_step {n : ℕ} {U : Finset ℕ} (hU : U ⊆ selectablePrimes n)
    {j : ℕ} (hj : j ∈ Finset.Icc 2 n) : step j (state n U (j-1)) = state n U j := by
  rw [state_pred n U hj, step]
  have hg := multiplier_ge_two hU (Finset.mem_Icc.mp hj).1
  have hh : ¬ j.Coprime (multiplier n U j * state n U j) := by
    change j.gcd (multiplier n U j * state n U j) ≠ 1
    rw [gcd_state hU j]
    omega
  rw [if_neg hh, gcd_state hU j, Nat.mul_div_cancel_left _ (by omega)]

private theorem trajectory_succ {n : ℕ} {U : Finset ℕ} (hU : U ⊆ selectablePrimes n)
    (k : ℕ) (hk : k < n) :
    b (state n U 1) (k+1) = state n U (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step (k+2) (b (state n U 1) (k+1)) = state n U (k+2)
    rw [ih (by omega)]
    have h := reverse_step hU (j := k+2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    simpa only [show k+2-1 = k+1 by omega] using h

private theorem trajectory {n : ℕ} {U : Finset ℕ} (hU : U ⊆ selectablePrimes n)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : b (state n U 1) k = state n U k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact trajectory_succ hU i (by omega)

private theorem starts_hit {n : ℕ} {U : Finset ℕ} (hU : U ⊆ selectablePrimes n)
    (hn : 1 ≤ n) : 1 ≤ state n U 1 ∧ Hits (state n U 1) n := by
  refine ⟨state_pos hU (by decide), ?_, ?_⟩
  · rw [trajectory hU hn le_rfl]
    simp [state]
  · intro k hk hkn
    rw [trajectory hU hk hkn.le]
    have hp := state_pred n U (j := k+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show k+1-1 = k by omega] at hp
    have hg := multiplier_ge_two hU (show 2 ≤ k+1 by omega)
    have hpos := state_pos hU (show 1 ≤ k+1 by omega)
    have hle := Nat.le_mul_of_pos_right (multiplier n U (k+1)) hpos
    omega

private theorem state_product (n : ℕ) {U : Finset ℕ} (hU : U ⊆ selectablePrimes n) :
    state n U 1 * (∏ p ∈ U, p) = ∏ j ∈ Finset.Ioc 1 n, j := by
  have hsplit : (∏ j ∈ Finset.Ioc 1 n, ∏ p ∈ choicesAt n U j, p) = ∏ p ∈ U, p := by
    apply Finset.prod_fiberwise_of_maps_to
    intro p hp
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp (lastMultiple_mem (hU hp))
    exact Finset.mem_Ioc.mpr ⟨by omega, hh⟩
  rw [← hsplit, state, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => multiplier_split hU j

private theorem starts_injective (n : ℕ) :
    Set.InjOn (fun U : Finset ℕ => state n U 1)
      (↑(selectablePrimes n).powerset : Set (Finset ℕ)) := by
  intro U hU V hV he
  have hUS := Finset.mem_powerset.mp hU
  have hVS := Finset.mem_powerset.mp hV
  have hpos := state_pos hUS (by decide : 1 ≤ 1)
  change state n U 1 = state n V 1 at he
  have heq : (∏ p ∈ U, p) = ∏ p ∈ V, p := Nat.eq_of_mul_eq_mul_left hpos
    ((state_product n hUS).trans ((state_product n hVS).symm.trans (by rw [he])))
  have sub_from_product {S T : Finset ℕ} (hS : S ⊆ selectablePrimes n)
      (hT : T ⊆ selectablePrimes n) (e : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S ⊆ T := by
    intro p hp
    have hpr := (facts_of_selectable (hS hp)).1
    have hd : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem (fun q => q) hp
    rw [e] at hd
    obtain ⟨q, hq, hpq⟩ := (hpr.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
    have eq := (Nat.prime_dvd_prime_iff_eq hpr (facts_of_selectable (hT hq)).1).mp hpq
    exact eq ▸ hq
  exact le_antisymm (sub_from_product hUS hVS heq) (sub_from_product hVS hUS heq.symm)

private theorem le_step_times {j : ℕ} (hj : 2 ≤ j) (x : ℕ) : x ≤ j * step j x := by
  unfold step
  split
  · exact (Nat.le_add_right x j).trans (Nat.le_mul_of_pos_left _ (by omega))
  · have hdiv : x.gcd j ∣ x := Nat.gcd_dvd_left x j
    rw [Nat.gcd_comm j x]
    calc
      x = x / x.gcd j * x.gcd j := (Nat.div_mul_cancel hdiv).symm
      _ ≤ x / x.gcd j * j :=
        Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right x j))
      _ = _ := Nat.mul_comm _ _

private theorem starts_finite (n : ℕ) (hn : 1 ≤ n) :
    {m : ℕ | 1 ≤ m ∧ Hits m n}.Finite := by
  apply (Set.finite_le_nat n.factorial).subset
  intro m hm
  have h (k : ℕ) : m ≤ (k+1).factorial * b m (k+1) := by
    induction k with
    | zero => simp [b]
    | succ k ih =>
      have hs := le_step_times (j := k+2) (by omega) (b m (k+1))
      change b m (k+1) ≤ (k+2) * b m (k+2) at hs
      calc
        m ≤ (k+1).factorial * b m (k+1) := ih
        _ ≤ (k+1).factorial * ((k+2)*b m (k+2)) := Nat.mul_le_mul_left _ hs
        _ = _ := by
          change _ = (k+1+1).factorial * b m (k+2)
          rw [Nat.factorial_succ (k+1)]
          ac_rfl
  have hb := h (n-1)
  rw [show n-1+1=n by omega, hm.2.1, mul_one] at hb
  exact hb

/-- Each subset of the primes in (sqrt(n), n/2] supplies a distinct start
whose first hit is at n. -/
theorem power_le_a (n : ℕ) (hn : 1 ≤ n) : 2^(selectablePrimes n).card ≤ a n := by
  let F : Finset ℕ → ℕ := fun U => state n U 1
  let P := (selectablePrimes n).powerset
  have hsub : F '' (↑P : Set (Finset ℕ)) ⊆ {m | 1 ≤ m ∧ Hits m n} := by
    rintro m ⟨U, hU, rfl⟩
    exact starts_hit (Finset.mem_powerset.mp hU) hn
  calc
    _ = (↑P : Set (Finset ℕ)).ncard := by
      rw [Set.ncard_coe_finset]
      exact (Finset.card_powerset _).symm
    _ = (F '' (↑P : Set (Finset ℕ))).ncard := (starts_injective n).ncard_image.symm
    _ ≤ a n := Set.ncard_le_ncard hsub (starts_finite n hn)

/-- A398786 has an exponential lower bound in the number of primes between
the square root and half of the index. -/
theorem primeCounting_power_le_a (n : ℕ) (hn : 1 ≤ n) :
    2^((n / 2).primeCounting - n.sqrt.primeCounting) ≤ a n := by
  have h : (n / 2).primesLE.filter (fun p => ¬n.sqrt < p) =
      (min (n / 2) n.sqrt).primesLE := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, not_lt, le_min_iff]
    tauto
  have hc := Finset.card_filter_add_card_filter_not (s := (n/2).primesLE)
    (fun p => n.sqrt < p)
  change (selectablePrimes n).card + _ = _ at hc
  rw [h, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc
  have hle : (n/2).primeCounting - n.sqrt.primeCounting ≤ (selectablePrimes n).card := by
    rcases le_total (n/2) n.sqrt with hh | hh
    · have hp : (n/2).primeCounting ≤ n.sqrt.primeCounting := by
        rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
        apply Finset.card_le_card
        intro p hp
        obtain ⟨h₁, h₂⟩ := Nat.mem_primesLE.mp hp
        exact Nat.mem_primesLE.mpr ⟨h₁.trans hh, h₂⟩
      omega
    · rw [min_eq_right hh] at hc
      omega
  exact (Nat.pow_le_pow_right (by decide) hle).trans (power_le_a n hn)

end A398786Lower

#print axioms A398786Lower.power_le_a
#print axioms A398786Lower.primeCounting_power_le_a


namespace A398786Lower

open Filter

private theorem counting_le_self (n : ℕ) : n.primeCounting ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hsub : n.primesLE ⊆ Finset.Icc 1 n := by
    intro p hp
    obtain ⟨hb, hp⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨hp.one_le, hb⟩
  exact (Finset.card_le_card hsub).trans_eq (by simp)

/-- Chebyshev's explicit lower bound gives exponential growth in n / log n. -/
theorem eventually_exp_le :
    ∀ᶠ n : ℕ in atTop, Real.exp ((Real.log 2)^2 * (n : ℝ) / (6 * Real.log (n : ℝ))) ≤ a n := by
  let ε := Real.log 2 / 12
  have logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε : 0 < ε := div_pos logTwoPos (by norm_num)
  have he := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).def hε
  have hnlog : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ ε * Real.sqrt n := by
    have H := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually he
    filter_upwards [H, eventually_ge_atTop (1 : ℕ)] with n h hn
    have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simpa only [Real.norm_of_nonneg (Real.log_nonneg hp), ← Real.sqrt_eq_rpow,
      Real.norm_of_nonneg (Real.sqrt_nonneg (n : ℝ))] using h
  filter_upwards [hnlog, eventually_ge_atTop (4 : ℕ)] with n hlog hn
  let m := n / 2
  let d := m.primeCounting - n.sqrt.primeCounting
  let L := Real.log (n : ℝ)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
  have hm1n : (m : ℝ) + 1 ≤ n := by
    exact_mod_cast (show m+1 ≤ n by dsimp [m]; omega)
  have hthird : (n : ℝ) ≤ 3 * (m : ℝ) := by
    exact_mod_cast (show n ≤ 3*m by dsimp [m]; omega)
  have hcheb := (div_le_iff₀ (Real.log_pos hm')).mp (Chebyshev.pi_ge m)
  have hlog_m : Real.log (m : ℝ) ≤ L := Real.log_le_log (by linarith) hmn
  have hlog_m1 : Real.log ((m : ℝ)+1) ≤ L := Real.log_le_log (by positivity) hm1n
  have hpi : (m.primeCounting : ℝ)*L ≥ (Real.log 2)*(n : ℝ)/3 - L := by
    have hmul := mul_le_mul_of_nonneg_left hlog_m (Nat.cast_nonneg (α := ℝ) m.primeCounting)
    have hhalf := mul_le_mul_of_nonneg_right hthird logTwoPos.le
    linarith
  have hsqrt : (n.sqrt : ℝ) ≤ Real.sqrt (n : ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).2 (by exact_mod_cast Nat.sqrt_le' n)
  have hs : Real.sqrt (n : ℝ) ≤ n := (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  have hsmall : (n.sqrt.primeCounting : ℝ) * L ≤ ε * (n : ℝ) := by
    have hpiS : (n.sqrt.primeCounting : ℝ) ≤ n.sqrt := by exact_mod_cast counting_le_self n.sqrt
    have hcast : (n.sqrt.primeCounting : ℝ) ≤ Real.sqrt n := hpiS.trans hsqrt
    have hmul := mul_le_mul_of_nonneg_right hcast hL.le
    have hmul' := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg (n : ℝ))
    dsimp [L] at hmul
    calc
      _ ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) := hmul
      _ ≤ Real.sqrt (n : ℝ) * (ε * Real.sqrt (n : ℝ)) := hmul'
      _ = _ := by
        rw [show ∀ x a : ℝ, x * (a * x) = a * x^2 by intros; ring,
          Real.sq_sqrt (by positivity)]
  have hlarge : L ≤ ε * (n : ℝ) :=
    hlog.trans (mul_le_mul_of_nonneg_left hs hε.le)
  have hdiffNat : m.primeCounting ≤ d + n.sqrt.primeCounting := by dsimp [d]; omega
  have hdiff : (m.primeCounting : ℝ) ≤ (d : ℝ) + n.sqrt.primeCounting := by exact_mod_cast hdiffNat
  have hdiffL := mul_le_mul_of_nonneg_right hdiff hL.le
  have hbudget : (Real.log 2)*(n : ℝ)/6 ≤ (d : ℝ)*L := by
    have heqn : ε * (n : ℝ) = Real.log 2 * (n : ℝ) / 12 := by dsimp [ε]; ring
    rw [heqn] at hsmall hlarge
    rw [add_mul] at hdiffL
    linarith
  have hbudget' := mul_le_mul_of_nonneg_left hbudget logTwoPos.le
  have hExp : (Real.log 2)^2 * (n : ℝ) / (6*L) ≤ (d : ℝ) * Real.log 2 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  calc
    _ ≤ Real.exp ((d : ℝ)*Real.log 2) := Real.exp_le_exp.mpr hExp
    _ = (2:ℝ)^d := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ _ := by exact_mod_cast primeCounting_power_le_a n (by omega)

end A398786Lower

#print axioms A398786Lower.eventually_exp_le

