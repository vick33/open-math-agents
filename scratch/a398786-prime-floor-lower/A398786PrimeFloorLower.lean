import OMAStatements.S_oeis_a398786

/-!
For each prime p between sqrt(n) and n/2 choose a final retained multiple
of p in the division trajectory. One may choose any of the n / p multiples.
The independent choices give distinct starts with first hit exactly n.

Source problem: https://oeis.org/A398786
Lean formalization by @vick33.
-/

open Finset
open OMA.S_oeis_a398786

namespace A398786FloorLower

/-- Primes whose square exceeds n and that have at least two multiples up to n. -/
def selectablePrimes (n : ℕ) : Finset ℕ :=
  (Nat.primesLE (n / 2)).filter (fun p => n.sqrt < p)

private theorem facts_of_selectable {n p : ℕ} (hp : p ∈ selectablePrimes n) :
    p.Prime ∧ n.sqrt < p ∧ 2 ≤ n / p := by
  obtain ⟨hp', hlow⟩ := Finset.mem_filter.mp hp
  obtain ⟨hhi, hprime⟩ := Nat.mem_primesLE.mp hp'
  refine ⟨hprime, hlow, (Nat.le_div_iff_mul_le hprime.pos).2 ?_⟩
  simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by decide : 0 < 2)).1 hhi

private theorem eq_of_large_primes_dvd {n p q j : ℕ} (hp : p ∈ selectablePrimes n)
    (hq : q ∈ selectablePrimes n) (hj : 0 < j) (hjn : j ≤ n) (hpj : p ∣ j) (hqj : q ∣ j) :
    p = q := by
  obtain ⟨hp', hps, _⟩ := facts_of_selectable hp
  obtain ⟨hq', hqs, _⟩ := facts_of_selectable hq
  by_contra hn
  have hc := (Nat.coprime_primes hp' hq').2 hn
  have hle : p * q ≤ n := (Nat.le_of_dvd hj (hc.mul_dvd_of_dvd_of_dvd hpj hqj)).trans hjn
  have hlarge : n.sqrt.succ ^ 2 ≤ p * q := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact (not_le_of_gt (Nat.lt_succ_sqrt' n)) (hlarge.trans hle)

private theorem not_square_dvd {n p j : ℕ} (hp : p ∈ selectablePrimes n)
    (hj : 0 < j) (hjn : j ≤ n) : ¬ p ^ 2 ∣ j := by
  intro hd
  have hps := (facts_of_selectable hp).2.1
  have hlarge : n.sqrt.succ ^ 2 ≤ p ^ 2 := by
    rw [pow_two, pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact (not_le_of_gt (Nat.lt_succ_sqrt' n)) (hlarge.trans ((Nat.le_of_dvd hj hd).trans hjn))

private abbrev Choices (n : ℕ) := ∀ p : (selectablePrimes n), Fin (n / p.val)

private def cutoff {n : ℕ} (T : Choices n) (p : selectablePrimes n) : ℕ :=
  p.val * ((T p).val + 1)

private theorem cutoff_le {n : ℕ} (T : Choices n) (p : selectablePrimes n) :
    cutoff T p ≤ n := by
  have h := (T p).isLt
  unfold cutoff
  apply (Nat.mul_le_mul_left _ (show (T p).val + 1 ≤ n / p.val by omega)).trans
  simpa [Nat.mul_comm] using Nat.div_mul_le_self n p.val

private def omitted {n : ℕ} (T : Choices n) (j : ℕ) : Finset (selectablePrimes n) :=
  (selectablePrimes n).attach.filter fun p => p.val ∣ j ∧ cutoff T p < j

private theorem mem_omitted {n : ℕ} {T : Choices n} {j : ℕ} {p : selectablePrimes n} :
    p ∈ omitted T j ↔ p.val ∣ j ∧ cutoff T p < j := by simp [omitted]

private theorem omitted_cases {n : ℕ} (T : Choices n) {j : ℕ}
    (hj : 0 < j) (hjn : j ≤ n) :
    omitted T j = ∅ ∨ ∃ p : selectablePrimes n,
      p.val ∣ j ∧ cutoff T p < j ∧ omitted T j = {p} := by
  classical
  rcases (omitted T j).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · exact Or.inl h
  · obtain ⟨hpj, hpc⟩ := mem_omitted.mp hp
    refine Or.inr ⟨p, hpj, hpc, Finset.eq_singleton_iff_unique_mem.2 ⟨hp, ?_⟩⟩
    intro q hq
    exact Subtype.ext (eq_of_large_primes_dvd q.property p.property hj hjn
      (mem_omitted.mp hq).1 hpj)

private def multiplier {n : ℕ} (T : Choices n) (j : ℕ) : ℕ :=
  j / (∏ p ∈ omitted T j, p.val)

private theorem multiplier_split {n : ℕ} (T : Choices n) {j : ℕ}
    (hj : 0 < j) (hjn : j ≤ n) :
    multiplier T j * (∏ p ∈ omitted T j, p.val) = j := by
  rcases omitted_cases T hj hjn with h | ⟨p, hd, _, h⟩
  · simp [multiplier, h]
  · simpa [multiplier, h] using Nat.div_mul_cancel hd

private theorem multiplier_dvd {n : ℕ} (T : Choices n) {j : ℕ}
    (hj : 0 < j) (hjn : j ≤ n) : multiplier T j ∣ j :=
  ⟨_, (multiplier_split T hj hjn).symm⟩

private theorem multiplier_ge_two {n : ℕ} (T : Choices n) {j : ℕ}
    (hj : 2 ≤ j) (hjn : j ≤ n) : 2 ≤ multiplier T j := by
  rcases omitted_cases T (by omega) hjn with h | ⟨p, hd, hc, h⟩
  · simpa [multiplier, h] using hj
  · obtain ⟨hp, _, _⟩ := facts_of_selectable p.property
    obtain ⟨k, rfl⟩ := hd
    rw [multiplier, h, prod_singleton, Nat.mul_div_cancel_left _ hp.pos]
    have hcut : p.val ≤ cutoff T p :=
      Nat.le_mul_of_pos_right _ (by omega)
    by_contra! hsmall
    have hle := Nat.mul_le_mul_left p.val (show k ≤ 1 by omega)
    simp only [Nat.mul_one] at hle
    omega

private theorem dvd_multiplier_iff {n : ℕ} (T : Choices n) (p : selectablePrimes n)
    {j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    p.val ∣ multiplier T j ↔ p.val ∣ j ∧ j ≤ cutoff T p := by
  constructor
  · intro hp
    refine ⟨hp.trans (multiplier_dvd T hj hjn), ?_⟩
    by_contra! hpc
    have hmem : p ∈ omitted T j := mem_omitted.mpr ⟨hp.trans (multiplier_dvd T hj hjn), hpc⟩
    rcases omitted_cases T hj hjn with h | ⟨q, _, _, h⟩
    · simp [h] at hmem
    · have hpq : p = q := by simpa [h] using hmem
      subst q
      have hsp : multiplier T j * p.val = j := by
        simpa [h] using multiplier_split T hj hjn
      exact not_square_dvd p.property hj hjn
        (by simpa [pow_two, hsp] using Nat.mul_dvd_mul_right hp p.val)
  · rintro ⟨hd, hc⟩
    rcases omitted_cases T hj hjn with h | ⟨q, hqd, hqc, h⟩
    · simpa [multiplier, h] using hd
    · have hqp : q = p := Subtype.ext
        (eq_of_large_primes_dvd q.property p.property hj hjn hqd hd)
      subst q
      exact (not_lt_of_ge hc hqc).elim

private def state {n : ℕ} (T : Choices n) (k : ℕ) : ℕ :=
  ∏ j ∈ Finset.Ioc k n, multiplier T j

private theorem state_pos {n : ℕ} (T : Choices n) {k : ℕ} (hk : 1 ≤ k) :
    0 < state T k :=
  prod_pos fun j hj => by
    obtain ⟨h, hn⟩ := Finset.mem_Ioc.mp hj
    have := multiplier_ge_two T (show 2 ≤ j by omega) hn
    omega

private theorem state_pred {n : ℕ} (T : Choices n) {j : ℕ} (hj : j ∈ Finset.Icc 2 n) :
    state T (j - 1) = multiplier T j * state T j := by
  obtain ⟨hj₂, hjn⟩ := Finset.mem_Icc.mp hj
  have he : Finset.Ioc (j-1) n = insert j (Finset.Ioc j n) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  unfold state
  rw [he, prod_insert]
  simp

private theorem gcd_state {n : ℕ} (T : Choices n) {j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    j.gcd (multiplier T j * state T j) = multiplier T j := by
  rcases omitted_cases T hj hjn with hempty | ⟨p, _, hpc, hpone⟩
  · have hm : multiplier T j = j := by simp [multiplier, hempty]
    rw [hm]
    exact Nat.gcd_eq_left_iff_dvd.mpr (Nat.dvd_mul_right j (state T j))
  · have hp := (facts_of_selectable p.property).1
    have hsplit : multiplier T j * p.val = j := by
      simpa only [hpone, prod_singleton] using multiplier_split T hj hjn
    have hnodvd : ¬ p.val ∣ state T j := hp.prime.not_dvd_finsetProd fun i hi hd => by
      obtain ⟨hlt, hle⟩ := Finset.mem_Ioc.mp hi
      have hh := ((dvd_multiplier_iff T p (by omega) hle).mp hd).2
      omega
    calc
      _ = (multiplier T j * p.val).gcd (multiplier T j * state T j) :=
        congrArg (fun k => k.gcd (multiplier T j * state T j)) hsplit.symm
      _ = _ := by
        rw [Nat.gcd_mul_left, (hp.coprime_iff_not_dvd.mpr hnodvd).gcd_eq_one, mul_one]

private theorem reverse_step {n : ℕ} (T : Choices n) {j : ℕ} (hj : j ∈ Finset.Icc 2 n) :
    step j (state T (j-1)) = state T j := by
  obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.mp hj
  rw [state_pred T hj, step]
  have hg := multiplier_ge_two T hj2 hjn
  have hh : ¬ j.Coprime (multiplier T j * state T j) := by
    change j.gcd (multiplier T j * state T j) ≠ 1
    rw [gcd_state T (by omega) hjn]
    omega
  rw [if_neg hh, gcd_state T (by omega) hjn, Nat.mul_div_cancel_left _ (by omega)]

private theorem trajectory_succ {n : ℕ} (T : Choices n) (k : ℕ) (hk : k < n) :
    b (state T 1) (k+1) = state T (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step (k+2) (b (state T 1) (k+1)) = state T (k+2)
    rw [ih (by omega)]
    have h := reverse_step T (j := k+2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    simpa only [show k+2-1 = k+1 by omega] using h

private theorem trajectory {n : ℕ} (T : Choices n) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    b (state T 1) k = state T k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact trajectory_succ T i (by omega)

private theorem starts_hit {n : ℕ} (T : Choices n) (hn : 1 ≤ n) :
    1 ≤ state T 1 ∧ Hits (state T 1) n := by
  refine ⟨state_pos T (by decide), ?_, ?_⟩
  · rw [trajectory T hn le_rfl]
    simp [state]
  · intro k hk hkn
    rw [trajectory T hk hkn.le]
    have hp := state_pred T (j := k+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show k+1-1 = k by omega] at hp
    have hg := multiplier_ge_two T (show 2 ≤ k+1 by omega) (show k+1 ≤ n by omega)
    have hpos := state_pos T (show 1 ≤ k+1 by omega)
    have hle := Nat.le_mul_of_pos_right (multiplier T (k+1)) hpos
    omega

private theorem factorization_multiplier {n : ℕ} (T : Choices n)
    (p : selectablePrimes n) {j : ℕ} (hj : 2 ≤ j) (hjn : j ≤ n) :
    (multiplier T j).factorization p.val = if p.val ∣ j ∧ j ≤ cutoff T p then 1 else 0 := by
  have hp := (facts_of_selectable p.property).1
  have hm := multiplier_ge_two T hj hjn
  have hm0 : multiplier T j ≠ 0 := by omega
  have hupper : (multiplier T j).factorization p.val ≤ 1 := by
    by_contra! hh
    exact not_square_dvd p.property (by omega) hjn
      (((hp.pow_dvd_iff_le_factorization hm0).mpr hh).trans (multiplier_dvd T (by omega) hjn))
  have hone : p.val ∣ multiplier T j ↔ 1 ≤ (multiplier T j).factorization p.val := by
    simpa only [pow_one] using (hp.pow_dvd_iff_le_factorization (k := 1) hm0)
  rw [dvd_multiplier_iff T p (by omega) hjn] at hone
  by_cases h : p.val ∣ j ∧ j ≤ cutoff T p
  · rw [if_pos h]
    have := hone.mp h
    omega
  · rw [if_neg h]
    have := fun hle : 1 ≤ (multiplier T j).factorization p.val => h (hone.mpr hle)
    omega

private theorem multiples_card {n : ℕ} (T : Choices n) (p : selectablePrimes n) :
    ((Ioc 1 n).filter (fun j => p.val ∣ j ∧ j ≤ cutoff T p)).card = (T p).val + 1 := by
  have hp := (facts_of_selectable p.property).1
  have hF : (Ioc 1 n).filter (fun j => p.val ∣ j ∧ j ≤ cutoff T p) =
      (Icc 1 ((T p).val + 1)).image (fun i => p.val * i) := by
    ext j
    constructor
    · intro hj
      obtain ⟨hj, hd, hc⟩ := mem_filter.mp hj
      obtain ⟨k, rfl⟩ := hd
      have hk1 : 1 ≤ k := by
        by_contra! hh
        have hkz : k = 0 := by omega
        simp [hkz] at hj
      have hk2 : k ≤ (T p).val + 1 := Nat.le_of_mul_le_mul_left hc hp.pos
      exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk1, hk2⟩, rfl⟩
    · intro hj
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
      obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
      have hcut : p.val * k ≤ cutoff T p := Nat.mul_le_mul_left _ hk2
      have hge : 2 ≤ p.val * k := hp.two_le.trans (Nat.le_mul_of_pos_right p.val (by omega))
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hcut.trans (cutoff_le T p)⟩,
        Nat.dvd_mul_right p.val k, hcut⟩
  rw [hF, card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left hp.pos h),
    Nat.card_Icc]
  omega

private theorem factorization_start {n : ℕ} (T : Choices n) (p : selectablePrimes n) :
    (state T 1).factorization p.val = (T p).val + 1 := by
  calc
    _ = ∑ j ∈ Ioc 1 n, (multiplier T j).factorization p.val := by
      unfold state
      apply Nat.factorization_prod_apply
      intro j hj
      obtain ⟨hj1, hjn⟩ := mem_Ioc.mp hj
      have := multiplier_ge_two T (by omega) hjn
      omega
    _ = ∑ j ∈ Ioc 1 n, if p.val ∣ j ∧ j ≤ cutoff T p then 1 else 0 := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨hj1, hjn⟩ := mem_Ioc.mp hj
      exact factorization_multiplier T p (by omega) hjn
    _ = ((Ioc 1 n).filter (fun j => p.val ∣ j ∧ j ≤ cutoff T p)).card := by
      rw [card_eq_sum_ones, sum_filter]
    _ = _ := multiples_card T p

private theorem starts_injective (n : ℕ) : Function.Injective (fun T : Choices n => state T 1) := by
  intro T U he
  funext p
  apply Fin.ext
  have h := congrArg (fun m : ℕ => m.factorization p.val) he
  rw [factorization_start T p, factorization_start U p] at h
  omega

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

/-- Each selectable prime p contributes n/p choices of its final retained
multiple. Its valuation in the resulting start recovers the choice. -/
theorem floor_product_le_a (n : ℕ) (hn : 1 ≤ n) :
    (∏ p ∈ selectablePrimes n, n / p) ≤ a n := by
  classical
  let F : Choices n → ℕ := fun T => state T 1
  have hsub : Set.range F ⊆ {m | 1 ≤ m ∧ Hits m n} := by
    rintro m ⟨T, rfl⟩
    exact starts_hit T hn
  calc
    _ = Fintype.card (Choices n) := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_fin, Finset.prod_coe_sort]
    _ = (Set.range F).ncard := by
      rw [Set.ncard_range_of_injective (starts_injective n), Nat.card_eq_fintype_card]
    _ ≤ a n := Set.ncard_le_ncard hsub (starts_finite n hn)

/-- The factor for a prime greater than n/2 is one, so the bound can be
written over all primes greater than the square root of n. -/
theorem large_primes_floor_product_le_a (n : ℕ) (hn : 1 ≤ n) :
    (∏ p ∈ ((Nat.primesLE n).filter (fun p => n.sqrt < p)), n / p) ≤ a n := by
  have hsub : selectablePrimes n ⊆ (Nat.primesLE n).filter (fun p => n.sqrt < p) := by
    intro p hp
    obtain ⟨hp0, hlow⟩ := mem_filter.mp hp
    obtain ⟨hhi, hpr⟩ := Nat.mem_primesLE.mp hp0
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hhi.trans (Nat.div_le_self _ _), hpr⟩, hlow⟩
  have hones : ∀ p ∈ (Nat.primesLE n).filter (fun p => n.sqrt < p),
      p ∉ selectablePrimes n → n / p = 1 := by
    intro p hp hpnot
    obtain ⟨hp0, hlow⟩ := mem_filter.mp hp
    obtain ⟨hhi, hpr⟩ := Nat.mem_primesLE.mp hp0
    have h1 : 1 ≤ n / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by simpa using hhi)
    have h2 : ¬ 2 ≤ n / p := by
      intro h
      apply hpnot
      have hh := (Nat.le_div_iff_mul_le hpr.pos).mp h
      have hp2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by simpa [Nat.mul_comm] using hh)
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp2, hpr⟩, hlow⟩
    omega
  rw [← prod_subset hsub hones]
  exact floor_product_le_a n hn

#print axioms floor_product_le_a
#print axioms large_primes_floor_product_le_a

end A398786FloorLower

