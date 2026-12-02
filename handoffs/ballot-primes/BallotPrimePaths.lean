import Mathlib

namespace BallotPrimePaths

/-- All partial sums, including the empty one, stay nonnegative. -/
private theorem take_min_length {α : Type*} (w : List α) (j : ℕ) :
    w.take (min j w.length) = w.take j := by
  by_cases h : j ≤ w.length
  · rw [min_eq_left h]
  · have h' : w.length ≤ j := by omega
    rw [min_eq_right h', List.take_of_length_le (le_refl _), List.take_of_length_le h']

def survives (h : ℤ) (w : List ℤ) : Prop := ∀ j, 0 ≤ h + (w.take j).sum

theorem survives_append_iff (h : ℤ) (u v : List ℤ) :
    survives h (u ++ v) ↔ survives h u ∧ survives (h + u.sum) v := by
  constructor
  · intro hyp
    constructor
    · intro j
      have hh := hyp (min j u.length)
      simpa [List.take_append, Nat.sub_eq_zero_of_le (min_le_right j u.length),
        take_min_length] using hh
    · intro j
      have hh := hyp (u.length + j)
      simpa [List.take_append, Nat.add_sub_cancel_left, List.take_of_length_le (by omega :
        u.length ≤ u.length + j), add_assoc] using hh
  · rintro ⟨hu, hv⟩ j
    rw [List.take_append, List.sum_append]
    by_cases hj : j ≤ u.length
    · simpa [Nat.sub_eq_zero_of_le hj] using hu j
    · simpa [List.take_of_length_le (show u.length ≤ j by omega), add_assoc] using
        hv (j-u.length)

def ballotFrom (h : ℕ) (w : List Bool) : Prop := ∀ j, (w.take j).count false ≤ h + (w.take j).count true

theorem ballotFrom_snoc (h : ℕ) (w : List Bool) (x : Bool) :
    ballotFrom h (w ++ [x]) ↔ ballotFrom h w ∧ (w ++ [x]).count false ≤ h + (w ++ [x]).count true := by
  constructor
  · intro hyp
    constructor
    · intro j
      have := hyp (min j w.length)
      simpa [List.take_append, Nat.sub_eq_zero_of_le (min_le_right j w.length),
        take_min_length] using this
    · simpa only [List.take_of_length_le (le_refl _)] using hyp (w ++ [x]).length
  · rintro ⟨hw, hall⟩ j
    by_cases hj : j ≤ w.length
    · simpa [List.take_append, Nat.sub_eq_zero_of_le hj] using hw j
    · simpa [List.take_of_length_le (show (w ++ [x]).length ≤ j by simp; omega)] using hall

theorem count_bits (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => simp
  | cons x w ih => cases x <;> simp only [List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false), List.count_cons_of_ne (by decide : false ≠ true), List.length_cons] <;> omega

/-- Valid paths of length n with d down-steps, newest step first. -/
def paths (h : ℕ) : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | n+1, 0 => (paths h n 0).image (List.cons true)
  | n+1, d+1 =>
      if 2*(d+1) ≤ n+1+h then
        (paths h n (d+1)).image (List.cons true) ∪ (paths h n d).image (List.cons false)
      else ∅

theorem mem_paths (h n d : ℕ) (w : List Bool) :
    w ∈ paths h n d ↔ w.length = n ∧ w.count false = d ∧ ballotFrom h w.reverse := by
  induction n generalizing d w with
  | zero =>
    cases d <;> cases w <;> simp [paths, ballotFrom]
  | succ n ih =>
    cases d with
    | zero =>
      cases w with
      | nil => simp [paths]
      | cons x w =>
        cases x <;> simp [paths, ih, ballotFrom_snoc]
        omega
    | succ d =>
      have aux := count_bits w
      by_cases good : 2*(d+1) ≤ n+1+h
      · cases w with
        | nil => simp [paths, good]
        | cons x w =>
          cases x <;> simp [paths, good, ih, ballotFrom_snoc] <;>
            have hc := count_bits w <;> omega
      · rw [paths, if_neg good]
        simp only [Finset.notMem_empty, false_iff, not_and]
        intro hl hd hb
        have hle := hb w.reverse.length
        rw [List.take_of_length_le (le_refl _), List.count_reverse, List.count_reverse] at hle
        omega

/-- Reflection correction for walks started at height h. -/
def correction (n h d : ℕ) : ℕ := if h < d then n.choose (d-(h+1)) else 0

private theorem correction_succ (n h d : ℕ) :
    correction (n+1) h (d+1) = correction n h d + correction n h (d+1) := by
  rcases lt_trichotomy d h with lt | eq | gt
  · simp [correction, show ¬ h < d+1 by omega, show ¬ h < d by omega]
  · subst d
    simp [correction]
  · have hs : d+1-(h+1) = (d-(h+1))+1 := by omega
    simp [correction, gt, show h < d+1 by omega, hs, Nat.choose_succ_succ]

private theorem disjoint_heads (s t : Finset (List Bool)) :
    Disjoint (s.image (List.cons true)) (t.image (List.cons false)) := by
  simp [Finset.disjoint_left]

private theorem image_cons_card (s : Finset (List Bool)) (b : Bool) :
    (s.image (List.cons b)).card = s.card :=
  Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)

theorem ballot_count (n h d : ℕ) (hd : 2*d ≤ n+h+1) :
    (paths h n d).card + correction n h d = n.choose d := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => simp [paths, correction]
    | succ d =>
      have : ¬ h < d+1 := by omega
      simp [paths, correction, this]
  | succ n ih =>
    cases d with
    | zero => simpa [paths, image_cons_card, correction] using ih 0 (by omega)
    | succ d =>
      by_cases good : 2*(d+1) ≤ n+1+h
      · have h1 := ih (d+1) (by omega)
        have h0 := ih d (by omega)
        rw [paths, if_pos good, Finset.card_union_of_disjoint (disjoint_heads _ _),
          image_cons_card, image_cons_card, correction_succ, Nat.choose_succ_succ]
        change (paths h n (d+1)).card + (paths h n d).card +
          (correction n h d + correction n h (d+1)) = n.choose d + n.choose (d+1)
        omega
      · by_cases hh : h < d+1
        · have hs : n+1-(d+1) = d+1-(h+1) := by omega
          have hsym := Nat.choose_symm (show d+1 ≤ n+1 by omega)
          rw [hs] at hsym
          simpa [paths, good, correction, hh] using hsym
        · simp [paths, good, correction, hh, Nat.choose_eq_zero_of_lt (by omega : n+1 < d+1)]

/-- The survivor count down to any terminal cutoff is a band of ordinary binomial coefficients. -/
theorem count_binomial_band (n h d : ℕ) (hd : 2*d ≤ n+h+1) :
    (∑ j ∈ Finset.range (d+1), (paths h n j).card) +
      (∑ j ∈ Finset.range (d-h), n.choose j) = ∑ j ∈ Finset.range (d+1), n.choose j := by
  induction d with
  | zero => simpa [correction] using ballot_count n h 0 (by omega)
  | succ d ih =>
    have h0 := ih (by omega)
    have h1 := ballot_count n h (d+1) hd
    by_cases hlt : h ≤ d
    · have he : d+1-h = d-h+1 := by omega
      have hh : h < d+1 := by omega
      simp only [he, Finset.sum_range_succ] at *
      simp [correction, hh] at h1
      omega
    · have he : d+1-h = 0 := by omega
      have he' : d-h = 0 := by omega
      simp [correction, show ¬ h < d+1 by omega] at h1
      simp only [he, he', Finset.range_zero, Finset.sum_empty, add_zero] at *
      rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun j ↦ n.choose j)]
      omega

theorem ballot_endpoint_count (n d : ℕ) (hd : 2*(d+1) ≤ n+1) :
    (paths 0 n (d+1)).card + n.choose d = n.choose (d+1) := by
  simpa [correction] using ballot_count n 0 (d+1) (by omega)

theorem ballot_total_count (n : ℕ) :
    ∑ j ∈ Finset.range (n/2+1), (paths 0 n j).card = n.choose (n/2) := by
  have hh := count_binomial_band n 0 (n/2) (by omega)
  rw [Nat.sub_zero, Finset.sum_range_succ (f := fun j ↦ n.choose j)] at hh
  omega


/-- The project criterion on natural-number digits is exactly the zero-height barrier. -/
def digitStep (d : ℕ) : ℤ := if d = 1 then 1 else if d = 0 then -1 else 0

theorem digitStep_sum (w : List ℕ) :
    (w.map digitStep).sum = (w.count 1 : ℤ) - w.count 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    by_cases h0 : a = 0
    · subst a
      simp [digitStep, ih]
      omega
    · by_cases h1 : a = 1
      · subst a
        simp [digitStep, ih]
        omega
      · simp [digitStep, ih, h0, h1]

theorem balanced_binary_suffixes_iff (n : ℕ) :
    (∀ k ≤ (Nat.digits 2 n).length, ((Nat.digits 2 n).take k).count 0 ≤
      ((Nat.digits 2 n).take k).count 1) ↔ survives 0 ((Nat.digits 2 n).map digitStep) := by
  set w := Nat.digits 2 n
  constructor
  · intro hyp j
    have hh := hyp (min j w.length) (min_le_right _ _)
    rw [take_min_length] at hh
    rw [← List.map_take, digitStep_sum]
    omega
  · intro hyp k _
    have hh := hyp k
    rw [← List.map_take, digitStep_sum] at hh
    omega

/-- Antiperiodicity annihilates each Fourier mode with even frequency. -/
theorem half_period_fourier_vanish (m : ℕ) (f : ℕ → ℂ) (z : ℂ)
    (hf : ∀ i < m, f (m+i) = -f i) (hz : z^m = 1) :
    ∑ i ∈ Finset.range (m+m), f i * z^i = 0 := by
  rw [Finset.sum_range_add]
  have hh : (∑ i ∈ Finset.range m, f (m+i) * z^(m+i)) =
      -(∑ i ∈ Finset.range m, f i * z^i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hf i (Finset.mem_range.mp hi), pow_add, hz]
    ring
  rw [hh, add_neg_cancel]

theorem lower_frequency_even (a j k : ℕ) (hk : k < j) : Even (a * 2^(j-k)) := by
  obtain ⟨t, ht⟩ : ∃ t, j-k = t+1 := ⟨j-k-1, by omega⟩
  rw [ht, pow_succ]
  exact ⟨a * 2^t, by ring⟩

theorem mixed_conductor (u v L j : ℕ) (hu : Odd u) (hL : Odd L) :
    2^j ∣ (L*2^j) / Nat.gcd (L*u+2*v) (L*2^j) := by
  have hoch : Odd (L*u+2*v) := hL.mul hu |>.add_even ⟨v, by ring⟩
  have hcop := (Nat.coprime_two_right.mpr hoch).pow_right j
  have hg : Nat.gcd (L*u+2*v) (L*2^j) = Nat.gcd (L*u+2*v) L :=
    hcop.symm.gcd_mul_right_cancel_right L
  rw [hg, Nat.mul_comm L, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
  exact dvd_mul_right _ _

end BallotPrimePaths

#print axioms BallotPrimePaths.survives_append_iff
#print axioms BallotPrimePaths.mem_paths
#print axioms BallotPrimePaths.ballot_endpoint_count
#print axioms BallotPrimePaths.ballot_total_count

#print axioms BallotPrimePaths.count_binomial_band

#print axioms BallotPrimePaths.balanced_binary_suffixes_iff
#print axioms BallotPrimePaths.mixed_conductor
#print axioms BallotPrimePaths.half_period_fourier_vanish
