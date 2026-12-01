import Mathlib

open Filter Finset
open scoped Topology BigOperators

namespace PrimeAverageBlocks

noncomputable def primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime n
noncomputable def primeSum (n : ℕ) : ℝ := ∑ k ∈ range n, (primeAt k : ℝ)
noncomputable def primeMean (n : ℕ) : ℝ := primeSum n / n
noncomputable def rootSum (n : ℕ) : ℝ := Real.sqrt (primeSum n)

lemma primeSum_succ (n : ℕ) : primeSum (n+1) = primeSum n + primeAt n := by
  simp [primeSum, sum_range_succ]

theorem primeMean_difference {n : ℕ} (hn : 0 < n) :
    primeMean (n+1) - primeMean n = (primeAt n - primeMean n) / (n+1) := by
  unfold primeMean
  rw [primeSum_succ, Nat.cast_add, Nat.cast_one]
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp
  ring

theorem rootSum_difference (n : ℕ) :
    rootSum (n+1) - rootSum n = primeAt n / (rootSum (n+1) + rootSum n) := by
  have hn : 0 ≤ primeSum n := by unfold primeSum; positivity
  have hp : (0 : ℝ) < primeAt n := by exact_mod_cast (Nat.prime_nth_prime n).pos
  have hs : 0 < primeSum (n+1) := by rw [primeSum_succ]; positivity
  have hd : 0 < rootSum (n+1) + rootSum n :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 hs) (Real.sqrt_nonneg _)
  apply (eq_div_iff hd.ne').2
  rw [sub_mul, mul_add, mul_add, mul_comm (rootSum n) (rootSum (n+1))]
  have h₁ := Real.sq_sqrt hs.le
  have h₂ := Real.sq_sqrt hn
  unfold rootSum
  nlinarith [primeSum_succ n]

/-- At every fixed offset, a slowly moving first difference gives an affine local model. -/
theorem affine_blocks (a g : ℕ → ℝ)
    (hincr : Tendsto (fun n => a (n+1) - a n - g n) atTop (𝓝 0))
    (hslow : Tendsto (fun n => g (n+1) - g n) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n => a (n+j) - a n - j*g n) atTop (𝓝 0) := by
  have drift (k : ℕ) : Tendsto (fun n => g (n+k) - g n) atTop (𝓝 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hslow.comp (tendsto_add_atTop_nat k)
      have hadd := hs.add ih
      simpa only [Function.comp_def, Nat.add_assoc, Nat.succ_eq_add_one, zero_add,
        sub_add_sub_cancel] using hadd
  induction j with
  | zero => simp
  | succ k ih =>
    have h := ((hincr.comp (tendsto_add_atTop_nat k)).add (drift k)).add ih
    simpa only [zero_add] using h.congr (by
      intro n
      simp only [Function.comp_apply, Nat.add_assoc, Nat.cast_add, Nat.cast_one]
      ring)

/-- Frequencies of a translated block retain only the sum and the first moment of its weights. -/
theorem block_character {ι : Type*} (w : Finset ι) (c : ι → ℝ) (j : ι → ℕ)
    (a g : ℕ → ℝ)
    (hincr : Tendsto (fun n => a (n+1) - a n - g n) atTop (𝓝 0))
    (hslow : Tendsto (fun n => g (n+1) - g n) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ i ∈ w, c i * a (n+j i)) -
      (∑ i ∈ w, c i) * a n - (∑ i ∈ w, c i * j i) * g n) atTop (𝓝 0) := by
  have h i := (affine_blocks a g hincr hslow (j i)).const_mul (c i)
  have he := tendsto_finsetSum w (fun i _ => h i)
  simpa only [mul_zero, sum_const_zero] using he.congr (by
    intro n
    simp only [mul_sub, sum_sub_distrib, sum_mul, mul_assoc])

/-- Every arithmetic progression on the real circle staying in a short arc has one ordinary
signed displacement throughout. -/
theorem no_wrap {L : ℝ} (hL : 2*L < 1) {r : ℕ}
    (x : ℕ → ℝ) (d : ℝ) (hin : ∀ i ≤ r, 0 ≤ x i ∧ x i ≤ L)
    (hcircle : ∀ i < r, ∃ k : ℤ, x (i+1) - x i = d + k) :
    ∀ i ≤ r, x i = x 0 + i * (x 1 - x 0) := by
  by_cases hr : r = 0
  · subst r; intro i hi; have : i = 0 := by omega
    simp [this]
  obtain ⟨k₀,h₀⟩ := hcircle 0 (by omega)
  simp only [Nat.zero_add] at h₀
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < r := by omega
    obtain ⟨k,hk⟩ := hcircle i hi'
    have hsi := hin (i+1) (by omega)
    have hii := hin i (by omega)
    have hz := hin 0 (by omega)
    have ho := hin 1 (by omega)
    have hpos : (k : ℝ) - k₀ < 1 := by linarith
    have hneg : (k₀ : ℝ) - k < 1 := by linarith
    have heq : k = k₀ := by
      have h₁ : k-k₀ < 1 := by exact_mod_cast hpos
      have h₂ : k₀-k < 1 := by exact_mod_cast hneg
      omega
    rw [heq] at hk
    have hrw := ih (by omega)
    push_cast
    linarith [show (i:ℝ)*(x 1-x 0) + (x 1-x 0) = ((i:ℝ)+1)*(x 1-x 0) by ring]

/-- The area of the allowable start/step triangle for a short arc and r+1 terms. -/
theorem short_arc_area (L R : ℝ) (hR : 0 < R) :
    2 * (∫ y in (0:ℝ)..L/R, (L - R*y)) = L^2/R := by
  have h₁ : IntervalIntegrable (fun _ : ℝ => L) MeasureTheory.volume 0 (L/R) := continuous_const.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun y : ℝ => R*y) MeasureTheory.volume 0 (L/R) := (by fun_prop : Continuous (fun y : ℝ => R*y)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h₁ h₂,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [sub_zero, zero_pow (by decide : (2:ℕ) ≠ 0), smul_eq_mul]
  field_simp
  ring

/-- A positive slow sweep through a target gives a whole consecutive run nearby. -/
theorem sweep_run (f : ℕ → ℝ) (n r : ℕ) {target δ : ℝ} (hδ : 0 ≤ δ)
    (hstart : f 0 ≤ target) (hend : target ≤ f n)
    (hstep : ∀ i < n+r, 0 ≤ f (i+1)-f i ∧ f (i+1)-f i ≤ δ) :
    ∃ i ≤ n, ∀ j ≤ r, target ≤ f (i+j) ∧ f (i+j) ≤ target + (j+1)*δ := by
  classical
  have hex : ∃ i, target ≤ f i := ⟨n, hend⟩
  let i := Nat.find hex
  have hi : i ≤ n := Nat.find_min' hex hend
  have hhit : target ≤ f i := Nat.find_spec hex
  have hfirst : f i ≤ target + δ := by
    by_cases hz : i = 0
    · simpa [hz] using (show f 0 ≤ target+δ by linarith)
    · have hlt : i-1 < i := by omega
      have hprev : ¬target ≤ f (i-1) := Nat.find_min hex hlt
      have hu := (hstep (i-1) (by omega)).2
      rw [show i-1+1 = i by omega] at hu
      linarith
  refine ⟨i,hi,?_⟩
  intro j hj
  induction j with
  | zero => simpa using And.intro hhit hfirst
  | succ j ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    obtain ⟨hc,hd⟩ := hstep (i+j) (by omega)
    rw [Nat.add_assoc] at hc hd
    push_cast
    constructor <;> nlinarith

end PrimeAverageBlocks
#print axioms PrimeAverageBlocks.sweep_run
#print axioms PrimeAverageBlocks.short_arc_area
#print axioms PrimeAverageBlocks.primeMean_difference
#print axioms PrimeAverageBlocks.rootSum_difference
#print axioms PrimeAverageBlocks.affine_blocks
#print axioms PrimeAverageBlocks.block_character
#print axioms PrimeAverageBlocks.no_wrap