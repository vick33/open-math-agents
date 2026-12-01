import Mathlib

namespace GreathouseDigitSums

/-- Rational separation of the frequency for every nonconstant character. -/
theorem frequency_separation {a d : ℕ} (ha : 0 < a) (had : a < d)
    (hc : d.Coprime 18) (j : ℤ) : 1 ≤ |(18 : ℝ) * a - d * j| := by
  have hn : (18 : ℤ) * a - d * j ≠ 0 := by
    intro hz
    have hh : (d : ℤ) ∣ 18 * (a : ℤ) := ⟨j, by linarith⟩
    have hd : d ∣ 18 * a := by exact_mod_cast hh
    exact (Nat.not_dvd_of_pos_of_lt ha had) (hc.dvd_of_dvd_mul_left hd)
  have hz : (1 : ℤ) ≤ |(18 : ℤ) * a - d * j| := by
    have := abs_pos.mpr hn
    omega
  exact_mod_cast hz

/-- Residuals for the base-100 digits 1, 2 and 10 eliminate both nuisance frequencies. -/
theorem decimal_block_spectral_gap {a d : ℕ} (ha : 0 < a) (had : a < d)
    (hc : d.Coprime 18) (t h : ℝ) (i j k : ℤ) :
    1 / (689 * (d : ℝ)^2) ≤
      (t + a / (d : ℝ) - h - i) ^ 2 +
      (8*t + 2*(a / (d : ℝ)) - 2*h - j) ^ 2 +
      (t + a / (d : ℝ) - 10*h - k) ^ 2 := by
  let u := t + a / (d : ℝ) - h - i
  let v := 8*t + 2*(a / (d : ℝ)) - 2*h - j
  let w := t + a / (d : ℝ) - 10*h - k
  let D : ℝ := d
  have hD : 0 < D := by dsimp [D]; exact_mod_cast (show 0 < d by omega)
  have heq : D * (26*u - 3*v - 2*w) =
      18*(a : ℝ) - D*((26*i - 3*j - 2*k : ℤ) : ℝ) := by
    dsimp [u,v,w,D]
    push_cast
    field_simp [show (d : ℝ) ≠ 0 from ne_of_gt hD]
    ring
  have hsep := frequency_separation ha had hc (26*i - 3*j - 2*k)
  change 1 ≤ |18*(a : ℝ) - D*((26*i - 3*j - 2*k : ℤ) : ℝ)| at hsep
  rw [← heq, abs_mul, abs_of_pos hD] at hsep
  have hsq : 1 ≤ D^2*(26*u-3*v-2*w)^2 := by
    have hh := mul_self_le_mul_self (show (0 : ℝ) ≤ 1 by norm_num) hsep
    rw [one_mul, mul_mul_mul_comm, ← sq, ← sq, sq_abs] at hh
    nlinarith [hh]
  have hcs : (26*u-3*v-2*w)^2 ≤ 689*(u^2+v^2+w^2) := by
    nlinarith [sq_nonneg (3*u+26*v), sq_nonneg (2*u+26*w), sq_nonneg (2*v-3*w)]
  change 1 / (689*D^2) ≤ u^2+v^2+w^2
  rw [div_le_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left hcs (sq_nonneg D)
  nlinarith


open Finset
open scoped BigOperators

/-- Finite Fourier inversion for a weighted residue class. -/
theorem weighted_residue {d : ℕ} [NeZero d] (A : Finset ℕ) (g : ℕ → ZMod d)
    (w : ℕ → ℂ) (r : ZMod d) :
    (d : ℂ) * ∑ n ∈ A.filter (fun n => g n = r), w n =
      ∑ h : ZMod d, ZMod.stdAddChar (-r*h) *
        ∑ n ∈ A, w n * ZMod.stdAddChar (g n * h) := by
  classical
  have orth (x : ZMod d) :
      ∑ h : ZMod d, ZMod.stdAddChar ((x-r)*h) = if x=r then (d : ℂ) else 0 := by
    by_cases h : x=r
    · simp [h]
    · simp only [h, if_false]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d (sub_ne_zero.mpr h))
  have hz (x h : ZMod d) :
      ZMod.stdAddChar (-r*h) * ZMod.stdAddChar (x*h) = ZMod.stdAddChar ((x-r)*h) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [mul_sum, mul_left_comm (ZMod.stdAddChar _) (w _), hz]
  rw [sum_comm]
  simp_rw [← mul_sum, orth]
  simp [sum_filter, mul_ite, Finset.mul_sum, mul_comm]

/-- Every single fiber inherits a uniform joint Fourier bound, independently of its index. -/
theorem weighted_residue_bound {d : ℕ} [NeZero d] (A : Finset ℕ) (g : ℕ → ZMod d)
    (w : ℕ → ℂ) (r : ZMod d) (U : ℝ)
    (hu : ∀ h : ZMod d, ‖∑ n ∈ A, w n * ZMod.stdAddChar (g n * h)‖ ≤ U) :
    ‖∑ n ∈ A.filter (fun n => g n = r), w n‖ ≤ U := by
  classical
  have hh := congrArg norm (weighted_residue A g w r)
  rw [norm_mul, Complex.norm_natCast] at hh
  have hs : (d : ℝ) * ‖∑ n ∈ A.filter (fun n => g n = r), w n‖ ≤ d*U := by
    rw [hh]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _h : ZMod d, U := by
        apply sum_le_sum
        intro h _
        rw [norm_mul, show ‖ZMod.stdAddChar (-r*h)‖ = 1 from Circle.norm_coe _, one_mul]
        exact hu h
      _ = _ := by simp
  exact le_of_mul_le_mul_left hs (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))

/-- The factor for an arbitrary mask is the number of admitted digit totals. -/
theorem masked_fourier_bound {d : ℕ} [NeZero d] (A : Finset ℕ) (g : ℕ → ZMod d)
    (w : ℕ → ℂ) (R : Finset (ZMod d)) (U : ℝ)
    (hu : ∀ h : ZMod d, ‖∑ n ∈ A, w n * ZMod.stdAddChar (g n * h)‖ ≤ U) :
    ‖∑ n ∈ A.filter (fun n => g n ∈ R), w n‖ ≤ R.card * U := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := R)
    (fun n hn => (mem_filter.mp hn).2)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _r ∈ R, U := by
      apply sum_le_sum
      intro r hr
      have hh := weighted_residue_bound A g w r U hu
      simpa [Finset.filter_filter, and_iff_right_of_imp (show ∀ {n}, g n = r → g n ∈ R by
        rintro n he; simpa [he] using hr)] using hh
    _ = _ := by simp

open Filter Finset
open scoped Topology

/-- Sieve moduli prime to every fixed exceptional integer with arbitrarily small
proportion of reduced residue classes. -/
theorem small_totient_moduli (B : ℕ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ d.Coprime B ∧ (d.totient : ℝ) / d < ε := by
  classical
  let f (n : ℕ) : ℝ := if n.Prime ∧ B < n then 1 / (n : ℝ) else 0
  have hn : ¬Summable f := by
    refine fun h => not_summable_one_div_on_primes ((summable_congr_cofinite ?_).mp h)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop B] with n hn
    simp [f, Set.indicator, hn]
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, -Real.log ε < ∑ n ∈ s, f n := by
    by_contra! h
    exact hn (summable_of_sum_le (fun n => by dsimp [f]; split <;> positivity) h)
  let t := s.filter (fun n => n.Prime ∧ B < n)
  have ht {p : ℕ} (hp : p ∈ t) : p.Prime ∧ B < p := (mem_filter.mp hp).2
  have hs' : -Real.log ε < ∑ p ∈ t, 1 / (p : ℝ) := by
    simpa [t, sum_filter, f] using hs
  let d := ∏ p ∈ t, p
  have hd : 0 < d := prod_pos fun p hp => (ht hp).1.pos
  have hc : d.Coprime B := Nat.coprime_prod_left_iff.mpr fun p hp =>
    (ht hp).1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hB (ht hp).2)
  refine ⟨d,hd,hc,?_⟩
  have hfact : d.primeFactors = t := Nat.primeFactors_prod fun _ h => (ht h).1
  have he : (d.totient : ℝ) = d * ∏ p ∈ t, (1 - (p : ℝ)⁻¹) := by
    have hh := Nat.totient_eq_mul_prod_factors d
    rw [hfact] at hh
    have hh' := congrArg (Rat.castHom ℝ) hh
    simpa using hh'
  rw [he, mul_div_cancel_left₀ _ (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0)]
  have he' : (∏ p ∈ t, (1 - (p : ℝ)⁻¹)) ≤ ∏ p ∈ t, Real.exp (-(1/(p:ℝ))) := by
    refine prod_le_prod ?_ ?_
    · intro p hp
      have hh : (1:ℝ) ≤ p := by exact_mod_cast (ht hp).1.one_le
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hh)
    · intro p hp
      simpa [one_div, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p : ℝ)⁻¹)
  apply he'.trans_lt
  rw [← Real.exp_sum, sum_neg_distrib, ← Real.exp_log hε]
  apply Real.exp_lt_exp.mpr
  linarith

open Filter Finset
open scoped Topology

/-- Proportion of a finite sample satisfying a decidable predicate. -/
noncomputable def proportion (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  ((s.filter P).card : ℝ) / s.card

theorem proportion_mono {s : Finset ℕ} {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ n, P n → Q n) : proportion s P ≤ proportion s Q := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (show s.filter P ⊆ s.filter Q from fun n hn =>
    mem_filter.mpr ⟨(mem_filter.mp hn).1,h n (mem_filter.mp hn).2⟩)

theorem proportion_or_le (s : Finset ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    proportion s (fun n => P n ∨ Q n) ≤ proportion s P + proportion s Q := by
  dsimp [proportion]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show (s.filter fun n => P n ∨ Q n).card ≤ _ from
    (Finset.card_le_card (show (s.filter fun n => P n ∨ Q n) ⊆ s.filter P ∪ s.filter Q by
      intro n hn
      obtain ⟨hn,hp|hq⟩ := mem_filter.mp hn
      · exact mem_union_left _ (mem_filter.mpr ⟨hn,hp⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hn,hq⟩))).trans (card_union_le _ _))

/-- Uniform residues of an integer observable on finite samples, outside a fixed modulus. -/
def ResidueLimits (S : ℕ → Finset ℕ) (f : ℕ → ℕ) (B : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → d.Coprime B → ∀ r < d,
    Tendsto (fun X => proportion (S X) (fun n => f n % d = r)) atTop (𝓝 (1 / (d : ℝ)))

theorem residue_subset_limit {S : ℕ → Finset ℕ} {f : ℕ → ℕ} {B d : ℕ}
    (hu : ResidueLimits S f B) (hd : 0 < d) (hc : d.Coprime B)
    (R : Finset ℕ) (hR : R ⊆ range d) :
    Tendsto (fun X => proportion (S X) (fun n => f n % d ∈ R)) atTop
      (𝓝 ((R.card : ℝ) / d)) := by
  classical
  have hh := tendsto_finsetSum R fun r hr => hu d hd hc r (mem_range.mp (hR hr))
  convert hh using 1
  · ext X
    dsimp [proportion]
    rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  · simp [div_eq_mul_inv]

/-- Equidistribution in the indicated moduli implies escape from every bounded value set.
No assumption on the growth of the sample is needed. -/
theorem bounded_values_limit {S : ℕ → Finset ℕ} {f : ℕ → ℕ} {B : ℕ} (hB : 0 < B)
    (hu : ResidueLimits S f B) (K : ℕ) :
    Tendsto (fun X => proportion (S X) (fun n => f n ≤ K)) atTop (𝓝 0) := by
  classical
  refine tendsto_order.mpr ⟨fun a ha => Filter.Eventually.of_forall fun X =>
    ha.trans_le (by unfold proportion; positivity), ?_⟩
  intro ε hε
  obtain ⟨d,hd,hc,he⟩ := small_totient_moduli B hB (ε / (K+1 : ℝ)) (by positivity)
  let R := (range d).filter (· ≤ K)
  have hl := residue_subset_limit hu hd hc R (filter_subset _ _)
  have hcard : R.card ≤ K+1 := by
    simpa using card_le_card (show R ⊆ range (K+1) from fun n hn =>
      mem_range.mpr (by have := (mem_filter.mp hn).2; omega))
  have htot : 1 ≤ d.totient := Nat.totient_pos.mpr hd
  have hlim : (R.card : ℝ)/d < ε := by
    have hh : (1:ℝ)/d ≤ (d.totient : ℝ)/d :=
      div_le_div_of_nonneg_right (by exact_mod_cast htot) (by positivity)
    have h := (lt_div_iff₀ (by positivity : 0 < (K:ℝ)+1)).mp (hh.trans_lt he)
    have hr : (R.card : ℝ)/d ≤ (K+1:ℝ)/d :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    apply hr.trans_lt
    linarith [show (K+1:ℝ)/d = (1/(d:ℝ))*(K+1) by ring]
  filter_upwards [hl.eventually_lt_const hlim] with X hX
  refine (proportion_mono (s := S X) (P := fun n => f n ≤ K) (Q := fun n => f n % d ∈ R) ?_).trans_lt hX
  intro n hn
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),(Nat.mod_le _ _).trans hn⟩

/-- Prime values have proportion tending to zero in every such equidistributed
sample. This includes arbitrary conditioning on another observable. -/
theorem prime_values_limit {S : ℕ → Finset ℕ} {f : ℕ → ℕ} {B : ℕ} (hB : 0 < B)
    (hu : ResidueLimits S f B) :
    Tendsto (fun X => proportion (S X) (fun n => (f n).Prime)) atTop (𝓝 0) := by
  classical
  refine tendsto_order.mpr ⟨fun a ha => Filter.Eventually.of_forall fun X =>
    ha.trans_le (by unfold proportion; positivity), ?_⟩
  intro ε hε
  obtain ⟨d,hd,hc,he⟩ := small_totient_moduli B hB ε hε
  let R := (range d).filter (d.Coprime ·)
  have hl := residue_subset_limit hu hd hc R (filter_subset _ _)
  have hb := bounded_values_limit hB hu d
  have hs := hl.add hb
  have hr : R.card = d.totient := (Nat.totient_eq_card_coprime d).symm
  have hh := hs.eventually_lt_const (show (R.card:ℝ)/d + 0 < ε by simpa [hr] using he)
  filter_upwards [hh] with X hX
  apply lt_of_le_of_lt _ hX
  apply le_trans _ (proportion_or_le (S X) (fun n => f n % d ∈ R) (fun n => f n ≤ d))
  apply proportion_mono
  intro n hn
  by_cases hh : f n ∣ d
  · exact Or.inr (Nat.le_of_dvd hd hh)
  · left
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ hd),?_⟩
    have hz := (hn.coprime_iff_not_dvd.mpr hh).symm
    rw [Nat.Coprime, Nat.gcd_rec] at hz
    exact (show (f n % d).Coprime d from hz).symm

/-- Weyl's criterion on finite cyclic groups for arbitrary samples of natural numbers. -/
theorem residue_limits_of_character_limits {S : ℕ → Finset ℕ} {f : ℕ → ℕ} {B : ℕ}
    (H : ∀ (d : ℕ) [NeZero d], d.Coprime B → ∀ h : ZMod d,
      Tendsto (fun X => (∑ n ∈ S X, ZMod.stdAddChar ((f n : ZMod d) * h)) / (S X).card)
        atTop (𝓝 (if h = 0 then (1:ℂ) else 0))) : ResidueLimits S f B := by
  classical
  intro d hd hc r hr
  let _ : NeZero d := ⟨hd.ne'⟩
  let m (X : ℕ) (h : ZMod d) : ℂ :=
    (∑ n ∈ S X, ZMod.stdAddChar ((f n : ZMod d) * h)) / (S X).card
  have hh := tendsto_finsetSum (Finset.univ : Finset (ZMod d)) fun h _ =>
    (H d hc h).const_mul (ZMod.stdAddChar (-(r:ZMod d)*h))
  have hl : Tendsto (fun X => ∑ h : ZMod d, ZMod.stdAddChar (-(r:ZMod d)*h) * m X h)
      atTop (𝓝 1) := by simpa [m, mul_ite] using hh
  have hi (X : ℕ) : (proportion (S X) (fun n => f n % d = r) : ℂ) =
      (∑ h : ZMod d, ZMod.stdAddChar (-(r:ZMod d)*h) * m X h) / (d:ℂ) := by
    have hu (n : ℕ) : ((f n : ZMod d) = (r : ZMod d)) ↔ f n % d = r := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hr]
    have hi := weighted_residue (S X) (fun n => (f n : ZMod d)) (fun _ => 1) (r : ZMod d)
    simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, hu] at hi
    dsimp [proportion, m]
    push_cast
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    rw [← hi]
    have hdn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  have hm := (hl.div_const (d:ℂ)).congr (fun X => (hi X).symm)
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp hm

/-- The nonzero character estimates and eventual positivity of the denominator
are the only hypotheses left by the finite Fourier/sieve reduction. -/
theorem prime_values_of_nontrivial_characters {S : ℕ → Finset ℕ} {f : ℕ → ℕ}
    {B : ℕ} (hB : 0 < B) (hS : ∀ᶠ X in atTop, (S X).Nonempty)
    (H : ∀ (d : ℕ) [NeZero d], d.Coprime B → ∀ h : ZMod d, h ≠ 0 →
      Tendsto (fun X => (∑ n ∈ S X, ZMod.stdAddChar ((f n : ZMod d) * h)) / (S X).card)
        atTop (𝓝 0)) :
    Tendsto (fun X => proportion (S X) (fun n => (f n).Prime)) atTop (𝓝 0) := by
  apply prime_values_limit hB
  apply residue_limits_of_character_limits
  intro d _ hc h
  by_cases hh : h = 0
  · subst h
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hS] with X hx
    simp [ne_of_gt (Finset.card_pos.mpr hx)]
  · simpa [hh] using H d hc h hh

def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum
def digitCubeSum (n : ℕ) : ℕ := ((Nat.digits 10 n).map fun a => a^3).sum
def primesTo (X : ℕ) : Finset ℕ := (Finset.range (X+1)).filter Nat.Prime
def conditioned (X : ℕ) : Finset ℕ := (primesTo X).filter (fun n => (digitCubeSum n).Prime)
def cubeModulus (X : ℕ) : ℕ := (primesTo X).sup digitCubeSum + 1

instance (X : ℕ) : NeZero (cubeModulus X) := ⟨by simp [cubeModulus]⟩

theorem cubeSum_lt_modulus {X n : ℕ} (hn : n ∈ primesTo X) :
    digitCubeSum n < cubeModulus X := Nat.lt_succ_of_le (Finset.le_sup hn)

theorem conditioned_eventually_nonempty : ∀ᶠ X in atTop, (conditioned X).Nonempty := by
  filter_upwards [eventually_ge_atTop 11] with X hX
  refine ⟨11,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by decide⟩,?_⟩⟩
  decide +kernel

/-- This finite bound uses only orthogonality in the indicated cyclic groups. -/
theorem conditional_character_bound {X d : ℕ} [NeZero d] (h : ZMod d) (U : ℝ)
    (H : ∀ t : ZMod (cubeModulus X), ‖∑ n ∈ primesTo X,
      ZMod.stdAddChar ((digitSum n : ZMod d) * h) *
      ZMod.stdAddChar ((digitCubeSum n : ZMod (cubeModulus X)) * t)‖ ≤ U) :
    ‖∑ n ∈ conditioned X, ZMod.stdAddChar ((digitSum n : ZMod d) * h)‖ ≤ cubeModulus X * U := by
  classical
  let R := Finset.univ.filter (fun t : ZMod (cubeModulus X) => t.val.Prime)
  have he : conditioned X = (primesTo X).filter (fun n =>
      (digitCubeSum n : ZMod (cubeModulus X)) ∈ R) := by
    ext n
    by_cases hn : n ∈ primesTo X
    · simp [conditioned,hn,R,ZMod.val_natCast,Nat.mod_eq_of_lt (cubeSum_lt_modulus hn)]
    · simp [conditioned,hn]
  have hU : 0 ≤ U := (norm_nonneg _).trans (H 0)
  rw [he]
  refine (masked_fourier_bound (primesTo X) _ _ R U H).trans ?_
  apply mul_le_mul_of_nonneg_right _ hU
  exact_mod_cast (show R.card ≤ cubeModulus X by simpa using Finset.card_le_univ R)

/-- An exact reduction of the corrected Greathouse conjecture to a joint prime
exponential-sum upper bound and its comparison with the conditioning count. -/
theorem corrected_from_joint_prime_estimates
    (H : ∀ (d : ℕ) [NeZero d], d.Coprime 18 → ∀ h : ZMod d, h ≠ 0 →
      ∃ U : ℕ → ℝ,
      (∀ X (t : ZMod (cubeModulus X)), ‖∑ n ∈ primesTo X,
        ZMod.stdAddChar ((digitSum n : ZMod d) * h) *
        ZMod.stdAddChar ((digitCubeSum n : ZMod (cubeModulus X)) * t)‖ ≤ U X) ∧
      Tendsto (fun X => (cubeModulus X : ℝ) * U X / (conditioned X).card) atTop (𝓝 0)) :
    Tendsto (fun X => proportion (conditioned X) (fun n => (digitSum n).Prime)) atTop (𝓝 0) := by
  apply prime_values_of_nontrivial_characters (B := 18) (by decide) conditioned_eventually_nonempty
  intro d _ hc h hh
  obtain ⟨U,hu,hlim⟩ := H d hc h hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero, norm_div, Complex.norm_natCast]
  apply squeeze_zero (fun X => by positivity) _ hlim
  intro X
  exact div_le_div_of_nonneg_right (conditional_character_bound h (U X) (hu X)) (by positivity)

/-- The formula using precisely the original denominators and filters. -/
theorem corrected_ratio_eq (X : ℕ) :
    proportion (conditioned X) (fun n => (digitSum n).Prime) =
      (((Finset.range (X+1)).filter (fun n =>
        n.Prime ∧ (digitCubeSum n).Prime ∧ (digitSum n).Prime)).card : ℝ) /
      ((Finset.range (X+1)).filter (fun n => n.Prime ∧ (digitCubeSum n).Prime)).card := by
  simp [proportion,conditioned,primesTo,Finset.filter_filter,and_assoc]

/-- Sum of a fixed digit weight in the chosen base. -/
def weightedDigits (b : ℕ) (g : ℕ → ℕ) (n : ℕ) : ℕ := ((Nat.digits b n).map g).sum

theorem weighted_step (b : ℕ) (hb : 1 < b) (g : ℕ → ℕ) (hg : g 0 = 0) (n : ℕ) :
    weightedDigits b g n = g (n % b) + weightedDigits b g (n/b) := by
  by_cases hn : n=0
  · simp [hn, weightedDigits, hg]
  · unfold weightedDigits
    nth_rw 1 [Nat.digits_eq_cons_digits_div hb hn]
    simp

/-- Two decimal digits can be combined into one base-100 word, including at the leading end. -/
theorem decimal_regroup (g : ℕ → ℕ) (hg : g 0 = 0) (n : ℕ) :
    weightedDigits 10 g n =
      weightedDigits 100 (fun u => g (u%10) + g (u/10)) n := by
  by_cases hn : n=0
  · simp [hn,weightedDigits]
  · rw [weighted_step 100 (by decide) _ (by simp [hg])]
    rw [weighted_step 10 (by decide) g hg n, weighted_step 10 (by decide) g hg (n/10)]
    have ih := decimal_regroup g hg (n/100)
    have h1 : n % 100 % 10 = n % 10 := by omega
    have h2 : n % 100 / 10 = n/10 % 10 := by omega
    have h3 : n / 10 / 10 = n/100 := by omega
    rw [h1,h2,h3,ih,add_assoc]
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)

theorem cube_modulus_length_bound (X : ℕ) :
    cubeModulus X ≤ 729 * (Nat.digits 10 X).length + 1 := by
  have hb (l : List ℕ) (hl : ∀ a ∈ l, a < 10) :
      (l.map (fun a => a^3)).sum ≤ 729*l.length := by
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha : a ≤ 9 := Nat.le_of_lt_succ (hl a (by simp))
      have hc : a^3 ≤ 729 := Nat.pow_le_pow_left ha 3
      have hh := ih fun n hn => hl n (by simp [hn])
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  apply Nat.add_le_add_right
  apply Finset.sup_le
  intro n hn
  have hnx : n ≤ X := by have := mem_range.mp (mem_filter.mp hn).1; omega
  exact (hb _ (fun d hd => Nat.digits_lt_base (by decide) hd)).trans
    (Nat.mul_le_mul_left 729 (Nat.le_length_digits_le 10 n X hnx))

/-- Marginal reduction to the one-variable prime character sum in the published
digital prime theorem. This matches the different literal statement in the checkout. -/
theorem marginal_from_cube_prime_estimates
    (H : ∀ (d : ℕ) [NeZero d], d.Coprime 18 → ∀ h : ZMod d, h ≠ 0 →
      Tendsto (fun X => (∑ n ∈ primesTo X, ZMod.stdAddChar ((digitCubeSum n : ZMod d) * h)) /
        (primesTo X).card) atTop (𝓝 0)) :
    Tendsto (fun X => (((Finset.range (X+1)).filter (fun n =>
        n.Prime ∧ (digitCubeSum n).Prime)).card : ℝ) / (primesTo X).card) atTop (𝓝 0) := by
  have hn : ∀ᶠ X in atTop, (primesTo X).Nonempty := by
    filter_upwards [eventually_ge_atTop 2] with X hX
    exact ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),by decide⟩⟩
  have h := prime_values_of_nontrivial_characters (S := primesTo) (f := digitCubeSum)
    (B := 18) (by decide) hn H
  simpa only [proportion, primesTo, filter_filter] using h

end GreathouseDigitSums
#print axioms GreathouseDigitSums.frequency_separation
#print axioms GreathouseDigitSums.decimal_block_spectral_gap
#print axioms GreathouseDigitSums.weighted_residue
#print axioms GreathouseDigitSums.weighted_residue_bound
#print axioms GreathouseDigitSums.masked_fourier_bound
#print axioms GreathouseDigitSums.small_totient_moduli
#print axioms GreathouseDigitSums.proportion_mono
#print axioms GreathouseDigitSums.proportion_or_le
#print axioms GreathouseDigitSums.residue_subset_limit
#print axioms GreathouseDigitSums.bounded_values_limit
#print axioms GreathouseDigitSums.prime_values_limit
#print axioms GreathouseDigitSums.residue_limits_of_character_limits
#print axioms GreathouseDigitSums.prime_values_of_nontrivial_characters
#print axioms GreathouseDigitSums.cubeSum_lt_modulus
#print axioms GreathouseDigitSums.conditioned_eventually_nonempty
#print axioms GreathouseDigitSums.conditional_character_bound
#print axioms GreathouseDigitSums.corrected_from_joint_prime_estimates
#print axioms GreathouseDigitSums.corrected_ratio_eq
#print axioms GreathouseDigitSums.weighted_step
#print axioms GreathouseDigitSums.decimal_regroup
#print axioms GreathouseDigitSums.cube_modulus_length_bound
#print axioms GreathouseDigitSums.marginal_from_cube_prime_estimates