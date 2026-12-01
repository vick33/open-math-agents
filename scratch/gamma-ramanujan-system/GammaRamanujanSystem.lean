/-
Copyright (c) 2024 David Loeffler, 2025 Chris Birkbeck, 2026 Seewoo Lee.
All rights reserved.

Released under Apache 2.0 license as described in the Mathlib LICENSE file.
Backported to the Mathlib revision pinned by Left to Solve from v4.34.0:
Mathlib/NumberTheory/ModularForms/Derivative.lean, RamanujanFormula.lean,
QExpansion.lean and EisensteinSeries/E2/Summable.lean.
-/
import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
Ramanujan's equations on the upper half plane and on integral formal power
series, including the chain rule for polynomial substitution and the
order-one discriminant solution. The complex analytic section backports the
Mathlib v4.34.0 identities and supporting lemmas to the pinned v4.33.1 setup.

The polynomial derivation is twelve times the operator of Nesterenko,
"Modular functions and transcendence questions" (1996),
https://doi.org/10.1070/SM1996v187n09ABEH000158. The series normalization
matches the earlier auxiliary-polynomial and fixed-weight work by
@brennanmceachran. The multiplicity estimate and algebraic independence of
special values are outside the scope of these identities.
-/


open UpperHalfPlane hiding I
open Real Complex Filter EisensteinSeries ModularForm Function Metric Set
open scoped Manifold MatrixGroups Topology

namespace OMA.GammaRamanujan

open Derivative
noncomputable section

local notation "𝕢" => Function.Periodic.qParam

section CuspLimits
variable {h : ℝ}

private lemma hasSum_cuspFunction_of_hasSum_punctured {f : ℍ → ℂ} (hh : 0 < h) {c : ℕ → ℂ}
    (hf : ∀ (τ : ℍ), HasSum (fun m ↦ c m • 𝕢 h τ ^ m) (f τ)) {q : ℂ} (hq : ‖q‖ < 1)
    (hq1 : q ≠ 0) : HasSum (fun m ↦ c m • q ^ m) (cuspFunction h f q) := by
  have h1 := Periodic.im_invQParam_pos_of_norm_lt_one hh hq hq1
  let τ : ℍ := ⟨Periodic.invQParam h q, h1⟩
  have h2 := (Periodic.cuspFunction_eq_of_nonzero h (f ∘ ofComplex) hq1)
  have : cuspFunction h f q = f τ := by simpa [UpperHalfPlane.ofComplex_apply_of_im_pos h1]
    using! h2
  grind [hf τ, Periodic.qParam_right_inv]

private lemma hasFPowerSeriesOnBall_update {f : ℍ → ℂ} (hh : 0 < h) {c : ℕ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (c m) • 𝕢 h τ ^ m) (f τ)) :
    HasFPowerSeriesOnBall (update (cuspFunction h f) 0 (c 0)) (.ofScalars ℂ c) 0 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr'
    · simp
    · lift r to NNReal using hr.ne_top
      let : FiniteDimensional ℝ ℂ := basisOneI.finiteDimensional_of_finite
      apply FormalMultilinearSeries.le_radius_of_summable
      simpa [smul_eq_mul, norm_mul, mul_comm, mul_left_comm, mul_assoc] using
        (hasSum_cuspFunction_of_hasSum_punctured hh hf (q := r) (by simpa using hr)
          (mod_cast hr')).summable.norm
  · simp
  · intro y hy
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
    rcases eq_or_ne y 0 with rfl | hy'
    · simpa +contextual [zero_pow_eq] using hasSum_ite_eq 0 (c 0)
    · simpa [update_of_ne hy', mul_comm]
        using hasSum_cuspFunction_of_hasSum_punctured hh hf hy hy'

/-- A function on the upper half plane that is given everywhere by a convergent `q`-expansion with
non-negative exponents, `f τ = ∑' m, c m * 𝕢 h τ ^ m`, tends to the constant term of its
`q`-expansion at `i∞`. -/
theorem tendsto_atImInfty_of_hasSum_qExpansion {f : ℍ → ℂ} {c : ℕ → ℂ} (hh : 0 < h)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m • 𝕢 h τ ^ m) (f τ)) :
    Tendsto f atImInfty (𝓝 (c 0)) := by
  have hfeq : f = fun τ : ℍ ↦ update (cuspFunction h f) 0 (c 0) (𝕢 h τ) := by
    funext τ
    rw [update_of_ne (Periodic.qParam_ne_zero _)]
    exact (hf τ).unique (hasSum_cuspFunction_of_hasSum_punctured hh hf
      (Periodic.norm_qParam_lt_one hh τ.im_pos) (exp_ne_zero _))
  rw [hfeq]
  simpa [update_self, Function.comp_def] using
    (hasFPowerSeriesOnBall_update hh hf).hasFPowerSeriesAt.continuousAt.tendsto.comp
      (qParam_tendsto_atImInfty hh)


end CuspLimits

open scoped ArithmeticFunction.sigma in
private theorem tendsto_E2_atImInfty : Tendsto E2 atImInfty (𝓝 1) :=
  tendsto_atImInfty_of_hasSum_qExpansion one_pos fun z ↦ by
    simpa only [Function.Periodic.qParam, ofReal_one, div_one] using hasSum_qExpansion_E2 (z := z)

private theorem tendsto_E_atImInfty {k : ℕ} {hk : 3 ≤ k} (hk2 : Even k) :
    Tendsto (E hk) atImInfty (𝓝 1) := by
  rw [← E_qExpansion_coeff_zero hk hk2]
  refine tendsto_atImInfty_of_hasSum_qExpansion (h := 1) (c := fun m => (qExpansion 1 (E hk)).coeff m) one_pos ?_
  intro τ
  simpa only [smul_eq_mul] using
    ModularForm.hasSum_qExpansion (f := E hk) one_pos one_mem_strictPeriods_SL τ

/-- A Cauchy estimate for the normalized derivative: if `F` is holomorphic on `ℍ` and bounded by
`M` at every point with imaginary part at least `z.im / 2`, then `‖D F z‖ ≤ M / (π * z.im)`. -/
private lemma norm_normalizedDerivOfComplex_le {F : ℍ → ℂ} (hF : MDiff F) {z : ℍ} {M : ℝ}
    (hM : ∀ w : ℍ, z.im / 2 ≤ w.im → ‖F w‖ ≤ M) : ‖D F z‖ ≤ M / (π * z.im) := by
  have h2 : 0 < z.im / 2 := half_pos z.im_pos
  have him : ∀ w ∈ Metric.closedBall (z : ℂ) (z.im / 2), z.im / 2 ≤ w.im := fun w hw ↦ by
    have h := (abs_im_le_norm (w - (z : ℂ))).trans (mem_closedBall_iff_norm.mp hw)
    rw [Complex.sub_im, UpperHalfPlane.coe_im, abs_le] at h
    linarith [h.1]
  have hbd (w) (hw : w ∈ Metric.sphere (↑z) (z.im / 2)) : ‖(F ∘ ofComplex) w‖ ≤ M := by
    have hwim := him w (Metric.sphere_subset_closedBall hw)
    rw [Function.comp_apply, ofComplex_apply_of_im_pos (h2.trans_le hwim)]
    exact hM _ hwim
  have hd : ‖deriv (F ∘ ofComplex) (z : ℂ)‖ ≤ M / (z.im / 2) :=
    norm_deriv_le_of_forall_mem_sphere_norm_le h2
      ((UpperHalfPlane.mdifferentiable_iff.mp hF).diffContOnCl_ball
        fun w hw ↦ h2.trans_le (him w hw)) hbd
  calc ‖D F z‖ = (2 * π)⁻¹ * ‖deriv (F ∘ ofComplex) (z : ℂ)‖ := by
        simp [normalizedDerivOfComplex, Real.pi_pos.le]
    _ ≤ (2 * π)⁻¹ * (M / (z.im / 2)) := by gcongr
    _ = M / (π * z.im) := by ring

/-- The normalized derivative `D F` of a holomorphic function `F` that is bounded at infinity
tends to `0` at infinity. Uses Cauchy estimate. -/
theorem isZeroAtImInfty_normalizedDerivOfComplex {F : ℍ → ℂ} (hF : MDiff F)
    (hb : IsBoundedAtImInfty F) : IsZeroAtImInfty (D F) := by
  rw [isBoundedAtImInfty_iff] at hb
  obtain ⟨M, A, hMA⟩ := hb
  rw [isZeroAtImInfty_iff]
  intro ε hε
  refine ⟨max (2 * A) (M / (π * ε)), fun z hz ↦ ?_⟩
  obtain ⟨hzA, hzε⟩ := max_le_iff.mp hz
  have hM : 0 ≤ M := (norm_nonneg _).trans (hMA z (by linarith [z.im_pos]))
  refine (norm_normalizedDerivOfComplex_le hF fun w hw ↦ hMA w (by linarith)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [(div_le_iff₀ (show (0 : ℝ) < π * ε by positivity)).mp hzε]

/-- The normalized derivative `D F` of a holomorphic function `F` that is bounded at infinity is
again bounded at infinity. -/
theorem isBoundedAtImInfty_normalizedDerivOfComplex {F : ℍ → ℂ} (hF : MDiff F)
    (hb : IsBoundedAtImInfty F) : IsBoundedAtImInfty (D F) :=
  (isZeroAtImInfty_normalizedDerivOfComplex hF hb).isBoundedAtImInfty

/-- The Serre derivative of a holomorphic function that is bounded at infinity is again bounded at
infinity. -/
theorem isBoundedAtImInfty_serreDerivative {F : ℍ → ℂ} (k : ℂ) (hF : MDiff F)
    (hb : IsBoundedAtImInfty F) : IsBoundedAtImInfty (serreDerivative k F) :=
  Asymptotics.IsBigO.sub (isBoundedAtImInfty_normalizedDerivOfComplex hF hb) <|
    ((Filter.const_boundedAtFilter atImInfty (k * 12⁻¹)).mul
      EisensteinSeries.isBoundedAtImInfty_E2).mul hb

/--
The Serre derivative preserves modularity: if `f` is a modular form of weight `k` for a subgroup
`Γ` of `SL(2, ℤ)`, then `∂ₖ f` is a modular form of weight `k + 2` for `Γ`.
-/
noncomputable def serreDerivativeMF {Γ : Subgroup (GL (Fin 2) ℝ)} (k : ℤ)
    (f : ModularForm Γ k) (hΓ : Γ ≤ 𝒮ℒ := by rfl) : ModularForm Γ (k + 2) where
  toFun := serreDerivative k f
  slash_action_eq' g hg := by
    obtain ⟨γ, rfl⟩ := hΓ hg
    exact serreDerivative_slash_invariant f.holo' (f.slash_action_eq' _ hg)
  holo' := serreDerivative_mdifferentiable k f.holo'
  bdd_at_cusps' {c} hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono hΓ)]
    intro γ hγ
    rw [serreDerivative_slash_equivariant (F := (f : ℍ → ℂ)) f.holo']
    exact isBoundedAtImInfty_serreDerivative k (f.holo'.slash k γ)
      ((OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono hΓ)).mp (f.bdd_at_cusps' hc) γ hγ)

@[simp]
lemma coe_serreDerivativeMF {Γ : Subgroup (GL (Fin 2) ℝ)} (k : ℤ) (f : ModularForm Γ k)
    (hΓ : Γ ≤ 𝒮ℒ) : serreDerivativeMF k f hΓ = serreDerivative k f := rfl


/-- The dimension argument: let `F` be a weight-`k'` modular form whose underlying function is
the Serre derivative `∂_κ f` of a holomorphic `f` with limit `l` at `i∞`. If the space of
weight-`k'` forms has rank one with a generator `g` tending to `1` at `i∞`, then
`∂_κ f = -(κ / 12) l • g`. -/
private lemma serreDerivative_eq_smul {k' : ℤ} {k l L : ℂ} {g F : ModularForm 𝒮ℒ k'}
    {f : ℍ → ℂ} (hF : F = serreDerivative k f)
    (hrank : Module.rank ℂ (ModularForm 𝒮ℒ k') = 1) (hf : MDiff f)
    (hl : Tendsto f atImInfty (𝓝 l)) (hg1 : Tendsto g atImInfty (𝓝 1))
    (hL : L = -(k * 12⁻¹ * l)) :
    serreDerivative k f = L • g := by
  have hg : g ≠ 0 := fun h ↦ one_ne_zero (tendsto_nhds_unique (h ▸ hg1) tendsto_const_nhds)
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_nonzero' g hg).mp (Module.rank_eq_one_iff_finrank_eq_one.mp hrank) F
  have hfg : serreDerivative k f = c • g := hF ▸ congrArg DFunLike.coe hc.symm
  have hlim : Tendsto (c • ⇑g) atImInfty (𝓝 (-(k * 12⁻¹ * l))) := hfg ▸ by
    simpa using (isZeroAtImInfty_normalizedDerivOfComplex hf (hl.isBigO_one ℝ)).sub
      ((tendsto_E2_atImInfty.const_mul (k * 12⁻¹)).mul hl)
  rw [hfg, hL, ← tendsto_nhds_unique (hg1.const_mul c) hlim, mul_one]

/-- **Ramanujan's formula for `E₄`**: `∂₄ E₄ = -E₆ / 3`. -/
theorem serreDerivative_E₄ : serreDerivative 4 E₄ = (-3⁻¹ : ℂ) • E₆ :=
  serreDerivative_eq_smul (F := serreDerivativeMF 4 E₄) rfl levelOne_weight_six_rank_one
    E₄.holo' (tendsto_E_atImInfty (by decide)) (tendsto_E_atImInfty (by decide)) (by norm_num)

/-- **Ramanujan's formula for `E₆`**: `∂₆ E₆ = -E₄² / 2`. -/
theorem serreDerivative_E₆ : serreDerivative 6 E₆ = (-2⁻¹ : ℂ) • E₄ ^ 2 :=
  have hlim : Tendsto (fun z ↦ E₄ z ^ 2) atImInfty (𝓝 1) := by
    simpa using (tendsto_E_atImInfty (k := 4) (by decide)).pow 2
  coe_pow E₄ 2 ▸ serreDerivative_eq_smul (F := serreDerivativeMF 6 E₆) (g := E₄.pow 2) rfl
    (by simpa [Nat.ModEq] using dimension_level_one 8 ⟨4, rfl⟩) E₆.holo'
    (tendsto_E_atImInfty (by decide)) hlim (by norm_num)

/-- The normalized derivative of the modular defect `D2 γ` is `-(γ₁₀)² / denom γ ²`. -/
lemma normalizedDerivOfComplex_D2 (γ : SL(2, ℤ)) :
    D (D2 γ) = fun z : ℍ ↦ -(γ 1 0 : ℂ) ^ 2 / denom γ z ^ 2 := by
  ext z
  have hcomp : (D2 γ ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)]
      fun w ↦ 2 * π * I * (γ 1 0 : ℂ) * denom γ w ^ (-1 : ℤ) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [EisensteinSeries.D2, ofComplex_apply_of_im_pos hw, div_eq_mul_inv]
  simp only [normalizedDerivOfComplex, (((hasDerivAt_denom_zpow γ (-1) z).const_mul
    (2 * π * I * (γ 1 0 : ℂ))).congr_of_eventuallyEq hcomp).deriv]
  push_cast [show ((γ : GL (Fin 2) ℝ) 1 0 : ℝ) = (γ 1 0 : ℝ) by norm_cast]
  field_simp

/-- Although `E₂` is only quasi-modular, its weight-1 Serre derivative `∂₁ E₂ = D E₂ - E₂² / 12`
is invariant under the weight-4 slash action of `SL(2, ℤ)`. -/
private lemma serreDerivativeOne_E2_slash (γ : SL(2, ℤ)) :
    serreDerivative 1 E2 ∣[(4 : ℤ)] γ = serreDerivative 1 E2 := by
  have hD2 : MDiff (D2 γ) := mdifferentiable_const.div (mdifferentiable_denom _) (denom_ne_zero _)
  -- One can apply slash-equivariance of Serre derivative after rewriting in terms of `∂₂`
  have h₁₂ : serreDerivative 1 E2 = serreDerivative 2 E2 + (12⁻¹ : ℂ) • (E2 * E2) := by
    ext z
    simp; ring
  have hslash : serreDerivative 1 E2 ∣[(4 : ℤ)] γ =
      serreDerivative 2 (E2 ∣[(2 : ℤ)] γ) +
        (12⁻¹ : ℂ) • ((E2 ∣[(2 : ℤ)] γ) * (E2 ∣[(2 : ℤ)] γ)) := by
    have heq : serreDerivative 2 E2 ∣[(4 : ℤ)] γ = serreDerivative 2 (E2 ∣[(2 : ℤ)] γ) := by
      grind [serreDerivative_slash_equivariant (k := 2) E2_mdifferentiable (γ := γ)]
    rw [h₁₂, SlashAction.add_slash, SL_smul_slash, heq, show (4 : ℤ) = 2 + 2 from rfl,
      mul_slash_SL2]
  -- Derivative of `D2`
  have hDD2 : D (D2 γ) = (1 / (24 * riemannZeta 2)) • (D2 γ * D2 γ) := by
    rw [normalizedDerivOfComplex_D2, riemannZeta_two]
    ext z
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, EisensteinSeries.D2]
    field_simp [denom_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    linear_combination -24 * (γ 1 0 : ℂ) ^ 2 * I_sq
  -- Substitute `E₂ ∣[2] γ = E₂ - (2 ζ(2))⁻¹ • D2 γ` and expand `∂₂` by linearity
  rw [hslash, E2_slash_action, serreDerivative_sub 2 E2 _ E2_mdifferentiable (hD2.const_smul _),
    serreDerivative_smul 2 _ (D2 γ) hD2]
  ext z
  simp [hDD2]
  ring

/-- The weight-1 Serre derivative of `E₂`, packaged as a modular form of weight `4`. -/
private def serreDerivativeOneE2 : ModularForm 𝒮ℒ 4 where
  toFun := serreDerivative 1 E2
  slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ serreDerivativeOne_E2_slash γ
  holo' := serreDerivative_mdifferentiable 1 E2_mdifferentiable
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ ↦
    (serreDerivativeOne_E2_slash γ).symm ▸
      isBoundedAtImInfty_serreDerivative 1 E2_mdifferentiable isBoundedAtImInfty_E2

/-- **Ramanujan's formula for `E₂`**: `∂₁ E₂ = -E₄ / 12`. -/
theorem serreDerivative_E₂ : serreDerivative 1 E2 = (-12⁻¹ : ℂ) • E₄ :=
  serreDerivative_eq_smul (F := serreDerivativeOneE2) rfl levelOne_weight_four_rank_one
    E2_mdifferentiable tendsto_E2_atImInfty (tendsto_E_atImInfty (by decide)) (by norm_num)

/-! ### Ramanujan's formulas in terms of `D` -/

/-- **Ramanujan's formula for `E₂`**: `D E₂ = (E₂² - E₄) / 12`. -/
theorem normalizedDerivOfComplex_E₂ : D E2 = (12⁻¹ : ℂ) • (E2 ^ 2 - E₄) := by
  linear_combination (norm := (funext z; simp; ring1)) serreDerivative_E₂

/-- **Ramanujan's formula for `E₄`**: `D E₄ = (E₂ E₄ - E₆) / 3`. -/
theorem normalizedDerivOfComplex_E₄ : D E₄ = (3⁻¹ : ℂ) • (E2 * E₄ - E₆) := by
  linear_combination (norm := (funext z; simp; ring1)) serreDerivative_E₄

/-- **Ramanujan's formula for `E₆`**: `D E₆ = (E₂ E₆ - E₄²) / 2`. -/
theorem normalizedDerivOfComplex_E₆ : D E₆ = (2⁻¹ : ℂ) • (E2 * E₆ - E₄ ^ 2) := by
  linear_combination (norm := (funext z; simp; ring1)) serreDerivative_E₆

end

end OMA.GammaRamanujan

#print axioms OMA.GammaRamanujan.normalizedDerivOfComplex_E₂
#print axioms OMA.GammaRamanujan.normalizedDerivOfComplex_E₄
#print axioms OMA.GammaRamanujan.normalizedDerivOfComplex_E₆

open UpperHalfPlane hiding I
open Real Complex Filter EisensteinSeries ModularForm Function Metric Set
open scoped Manifold MatrixGroups Topology ArithmeticFunction.sigma

namespace OMA.GammaRamanujan

open Derivative
noncomputable section

local notation "𝕢" => Function.Periodic.qParam (1 : ℝ)

private theorem E2_periodic : Periodic (E2 ∘ ofComplex) (1 : ℝ) := by
  intro z
  change E2 (ofComplex (z+(1:ℝ))) = E2 (ofComplex z)
  have him : (z+(1:ℝ) : ℂ).im = z.im := by simp
  by_cases hz : 0 < z.im
  · have hpos : 0 < (z+(1:ℝ) : ℂ).im := him ▸ hz
    have hexp : Complex.exp (2 * π * I * (z+(1:ℝ))) =
        Complex.exp (2 * π * I * z) := by
      rw [mul_add, Complex.exp_add]
      simp [Complex.exp_two_pi_mul_I]
    rw [ofComplex_apply_of_im_pos hpos, ofComplex_apply_of_im_pos hz,
      E2_eq_tsum_cexp, E2_eq_tsum_cexp]
    simp only [hexp]
  · have hle : (z+(1:ℝ) : ℂ).im ≤ 0 := him ▸ not_lt.mp hz
    rw [ofComplex_apply_of_im_nonpos hle, ofComplex_apply_of_im_nonpos (not_lt.mp hz)]

private theorem hasDerivAt_nome (z : ℂ) :
    HasDerivAt 𝕢 ((2*π*I)*𝕢 z) z := by
  have hc : HasDerivAt (fun w : ℂ => (2*π*I)*w) (2*π*I) z := by
    simpa using (hasDerivAt_id z).const_mul (2*π*I)
  change HasDerivAt (fun w : ℂ => Complex.exp (2*π*I*w / (1:ℝ))) _ z
  simpa [Function.Periodic.qParam, ofReal_one, div_one, mul_comm] using hc.cexp

private theorem normalized_derivative_nome {f : ℍ → ℂ}
    (hper : Periodic (f ∘ ofComplex) (1 : ℝ)) (hhol : MDiff f)
    (hbd : IsBoundedAtImInfty f) (z : ℍ) :
    D f z = 𝕢 z * deriv (cuspFunction 1 f) (𝕢 z) := by
  have hd : DifferentiableAt ℂ (cuspFunction 1 f) (𝕢 z) :=
    differentiableAt_cuspFunction one_pos hper hhol hbd
      (Periodic.norm_qParam_lt_one one_pos z.im_pos)
  have heq : (f ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)] (cuspFunction 1 f ∘ 𝕢) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw, Function.comp_apply]
    exact (eq_cuspFunction ⟨w,hw⟩ one_ne_zero hper).symm
  have hder := (hd.hasDerivAt.comp (z : ℂ) (hasDerivAt_nome z)).congr_of_eventuallyEq heq
  rw [normalizedDerivOfComplex, hder.deriv]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]

private theorem cusp_derivative_germ {f : ℍ → ℂ}
    (hper : Periodic (f ∘ ofComplex) (1 : ℝ)) (hhol : MDiff f)
    (hbd : IsBoundedAtImInfty f) :
    cuspFunction 1 (D f) =ᶠ[𝓝 (0 : ℂ)] (fun q => q * deriv (cuspFunction 1 f) q) := by
  have ha := analyticAt_cuspFunction_zero one_pos hper hhol hbd
  have hEq {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
      cuspFunction 1 (D f) q = q * deriv (cuspFunction 1 f) q := by
    have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0
    rw [cuspFunction, Periodic.cuspFunction_eq_of_nonzero _ _ hq0,
      Function.comp_apply, ofComplex_apply_of_im_pos him, normalized_derivative_nome hper hhol hbd]
    rw [show (𝕢 (⟨Periodic.invQParam 1 q,him⟩ : ℍ)) = q from
      Periodic.qParam_right_inv one_ne_zero hq0]
  have hEqNE : cuspFunction 1 (D f) =ᶠ[𝓝[≠] (0 : ℂ)] (fun q => q * deriv (cuspFunction 1 f) q) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℂ) zero_lt_one),
      self_mem_nhdsWithin] with q hq hq0
    exact hEq (mem_ball_zero_iff.mp hq) hq0
  have hcont : ContinuousAt (fun q : ℂ => q * deriv (cuspFunction 1 f) q) 0 :=
    continuousAt_id.mul ha.deriv.continuousAt
  have h0 : cuspFunction 1 (D f) 0 = 0 := by
    rw [cuspFunction, Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
    have hlim := (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hEqNE.symm
    simpa [cuspFunction] using hlim.limUnder_eq
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with q hq
  rcases eq_or_ne q 0 with rfl | hq0
  · simpa using h0
  · exact hEq (mem_ball_zero_iff.mp hq) hq0

/-- Conversion of the normalized derivative on the upper half plane to
the Euler derivative of its formal q-expansion. -/
theorem qExpansion_normalized_derivative {f : ℍ → ℂ}
    (hper : Periodic (f ∘ ofComplex) (1 : ℝ)) (hhol : MDiff f)
    (hbd : IsBoundedAtImInfty f) :
    qExpansion 1 (D f) = PowerSeries.X * PowerSeries.derivative ℂ (qExpansion 1 f) := by
  have ha := analyticAt_cuspFunction_zero one_pos hper hhol hbd
  have heq := cusp_derivative_germ hper hhol hbd
  ext n
  cases n with
  | zero =>
    rw [qExpansion_coeff, heq.iteratedDeriv_eq 0]
    rw [show PowerSeries.X * PowerSeries.derivative ℂ (qExpansion 1 f) =
          PowerSeries.X ^ 1 * PowerSeries.derivative ℂ (qExpansion 1 f) by simp]
    simp
  | succ n =>
    rw [qExpansion_coeff, heq.iteratedDeriv_eq (n+1)]
    change (↑(n+1).factorial : ℂ)⁻¹ *
      iteratedDeriv (n+1) ((id : ℂ → ℂ) * deriv (cuspFunction 1 f)) 0 = _
    rw [iteratedDeriv_mul contDiffAt_id ha.deriv.contDiffAt]
    rw [Finset.sum_eq_single 1]
    · rw [show PowerSeries.X * PowerSeries.derivative ℂ (qExpansion 1 f) =
          PowerSeries.X ^ 1 * PowerSeries.derivative ℂ (qExpansion 1 f) by simp,
        PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_derivative, qExpansion_coeff]
      simp [iteratedDeriv_id, Nat.choose_one_right, ← iteratedDeriv_succ']
      ring
    · intro i _ hi
      simp [iteratedDeriv_id, hi]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))

private theorem cusp_analytic_mul {u v : ℍ → ℂ}
    (hu : AnalyticAt ℂ (cuspFunction 1 u) 0) (hv : AnalyticAt ℂ (cuspFunction 1 v) 0) :
    AnalyticAt ℂ (cuspFunction 1 (u*v)) 0 := by
  rw [UpperHalfPlane.cuspFunction_mul hu.continuousAt hv.continuousAt]
  exact hu.mul hv

private theorem cusp_analytic_sub {u v : ℍ → ℂ}
    (hu : AnalyticAt ℂ (cuspFunction 1 u) 0) (hv : AnalyticAt ℂ (cuspFunction 1 v) 0) :
    AnalyticAt ℂ (cuspFunction 1 (u-v)) 0 := by
  rw [UpperHalfPlane.cuspFunction_sub hu.continuousAt hv.continuousAt]
  exact hu.sub hv

private theorem cusp_analytic_E2 : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
  analyticAt_cuspFunction_zero one_pos E2_periodic E2_mdifferentiable isBoundedAtImInfty_E2

private theorem cusp_analytic_E4 : AnalyticAt ℂ (cuspFunction 1 E₄) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL

private theorem cusp_analytic_E6 : AnalyticAt ℂ (cuspFunction 1 E₆) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL

/-- Euler derivative q*d/dq of a formal series. -/
noncomputable def euler {R : Type*} [CommSemiring R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.X * PowerSeries.derivative R f

theorem q_ramanujan :
    euler (qExpansion 1 E2) = (12⁻¹ : ℂ) • ((qExpansion 1 E2)^2 - qExpansion 1 E₄) ∧
    euler (qExpansion 1 E₄) = (3⁻¹ : ℂ) • (qExpansion 1 E2 * qExpansion 1 E₄ - qExpansion 1 E₆) ∧
    euler (qExpansion 1 E₆) = (2⁻¹ : ℂ) • (qExpansion 1 E2 * qExpansion 1 E₆ - (qExpansion 1 E₄)^2) := by
  have P := cusp_analytic_E2
  have Q := cusp_analytic_E4
  have R := cusp_analytic_E6
  refine ⟨?_,?_,?_⟩
  · rw [euler, ← qExpansion_normalized_derivative E2_periodic E2_mdifferentiable
      isBoundedAtImInfty_E2, normalizedDerivOfComplex_E₂, pow_two,
      UpperHalfPlane.qExpansion_smul (cusp_analytic_sub (cusp_analytic_mul P P) Q),
      UpperHalfPlane.qExpansion_sub (cusp_analytic_mul P P) Q, UpperHalfPlane.qExpansion_mul P P, pow_two]
  · rw [euler, ← qExpansion_normalized_derivative
      (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL) E₄.holo'
      (ModularFormClass.bdd_at_infty E₄), normalizedDerivOfComplex_E₄,
      UpperHalfPlane.qExpansion_smul (cusp_analytic_sub (cusp_analytic_mul P Q) R),
      UpperHalfPlane.qExpansion_sub (cusp_analytic_mul P Q) R, UpperHalfPlane.qExpansion_mul P Q]
  · rw [euler, ← qExpansion_normalized_derivative
      (SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL) E₆.holo'
      (ModularFormClass.bdd_at_infty E₆), normalizedDerivOfComplex_E₆, pow_two,
      UpperHalfPlane.qExpansion_smul (cusp_analytic_sub (cusp_analytic_mul P R) (cusp_analytic_mul Q Q)),
      UpperHalfPlane.qExpansion_sub (cusp_analytic_mul P R) (cusp_analytic_mul Q Q),
      UpperHalfPlane.qExpansion_mul P R, UpperHalfPlane.qExpansion_mul Q Q, pow_two]

/-- Formal Eisenstein coefficients, in the convention used by the
earlier auxiliary-polynomial and fixed-weight multiplicity proofs. -/
noncomputable def eis (s : ℕ) (c : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => if n = 0 then 1 else c * (ArithmeticFunction.sigma s n : ℤ))

private theorem eis_map_E2 :
    PowerSeries.map (Int.castRingHom ℂ) (eis 1 (-24)) = qExpansion 1 E2 := by
  ext n
  rw [PowerSeries.coeff_map, eis, PowerSeries.coeff_mk]
  let c (m : ℕ) : ℂ := if m=0 then 1 else -24*(ArithmeticFunction.sigma 1 m : ℂ)
  have hc (τ : ℍ) : HasSum (fun m => c m • 𝕢 τ ^ m) (E2 τ) := by
    simpa only [c, Function.Periodic.qParam, ofReal_one, div_one] using hasSum_qExpansion_E2 (z := τ)
  let _ : FunLike (ℍ → ℂ) ℍ ℂ := ⟨id, Function.injective_id⟩
  have eqn : c n = (qExpansion 1 E2).coeff n :=
    UpperHalfPlane.qExpansion_coeff_unique (F := ℍ → ℂ) (h := 1) E2 (c := c)
      one_pos cusp_analytic_E2 hc n
  calc
    _ = c n := by
      change (((if n = 0 then 1 else (-24 : ℤ)*(ArithmeticFunction.sigma 1 n : ℤ)) : ℤ) : ℂ) = c n
      by_cases hn : n=0
      · simp only [c,if_pos hn,Int.cast_one]
      · simp only [c,if_neg hn,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast]
    _ = _ := eqn

private theorem eis_map_E4 :
    PowerSeries.map (Int.castRingHom ℂ) (eis 3 240) = qExpansion 1 E₄ := by
  ext n
  rw [PowerSeries.coeff_map, eis, PowerSeries.coeff_mk]
  change ((Int.castRingHom ℂ) _) = (qExpansion 1 (E (by decide : 3 ≤ 4))).coeff n
  rw [E_qExpansion_coeff (by decide : 3 ≤ 4) (by decide) n]
  split_ifs <;> norm_num [show bernoulli 4 = -1/30 by decide +kernel]

private theorem eis_map_E6 :
    PowerSeries.map (Int.castRingHom ℂ) (eis 5 (-504)) = qExpansion 1 E₆ := by
  ext n
  rw [PowerSeries.coeff_map, eis, PowerSeries.coeff_mk]
  change ((Int.castRingHom ℂ) _) = (qExpansion 1 (E (by decide : 3 ≤ 6))).coeff n
  rw [E_qExpansion_coeff (by decide : 3 ≤ 6) (by decide) n]
  split_ifs <;> norm_num [show bernoulli 6 = 1/42 by decide +kernel]

private theorem map_euler {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (u : PowerSeries R) : PowerSeries.map f (euler u) = euler (PowerSeries.map f u) := by
  have h : PowerSeries.map f (PowerSeries.derivative R u) =
      PowerSeries.derivative S (PowerSeries.map f u) := by
    ext n
    simp [PowerSeries.coeff_derivative]
  simp [euler,h]

/-- The Ramanujan differential system over integral power series.
Multiplication by 12, 3 and 2 keeps the relations integral. -/
theorem integral_ramanujan :
    12*euler (eis 1 (-24)) = (eis 1 (-24))^2 - eis 3 240 ∧
    3*euler (eis 3 240) = eis 1 (-24)*eis 3 240 - eis 5 (-504) ∧
    2*euler (eis 5 (-504)) = eis 1 (-24)*eis 5 (-504) - (eis 3 240)^2 := by
  have inj := PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  obtain ⟨D2,D4,D6⟩ := q_ramanujan
  refine ⟨inj ?_, inj ?_, inj ?_⟩
  · simp only [map_mul,map_ofNat,map_euler,eis_map_E2,eis_map_E4,D2,map_pow,map_sub]
    rw [← map_ofNat (algebraMap ℂ (PowerSeries ℂ)) 12, ← Algebra.smul_def, smul_smul]
    norm_num
  · simp only [map_mul,map_ofNat,map_euler,eis_map_E2,eis_map_E4,eis_map_E6,D4,map_sub]
    rw [← map_ofNat (algebraMap ℂ (PowerSeries ℂ)) 3, ← Algebra.smul_def, smul_smul]
    norm_num
  · simp only [map_mul,map_ofNat,map_euler,eis_map_E2,eis_map_E4,eis_map_E6,D6,map_pow,map_sub]
    rw [← map_ofNat (algebraMap ℂ (PowerSeries ℂ)) 2, ← Algebra.smul_def, smul_smul]
    norm_num

/-- A substitution intertwines two derivations once it intertwines them on the variables. -/
theorem derivation_substitution {ι A R : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (D₁ : Derivation R (MvPolynomial ι R) (MvPolynomial ι R))
    (D₂ : A → A) (v : ι → A)
    (dC : ∀ a : R, D₂ (algebraMap R A a) = 0)
    (dAdd : ∀ a b, D₂ (a+b) = D₂ a+D₂ b)
    (dMul : ∀ a b, D₂ (a*b) = a*D₂ b+b*D₂ a)
    (hv : ∀ i, MvPolynomial.aeval v (D₁ (MvPolynomial.X i)) = D₂ (v i))
    (f : MvPolynomial ι R) :
    MvPolynomial.aeval v (D₁ f) = D₂ (MvPolynomial.aeval v f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.C_eq_algebraMap, Derivation.map_algebraMap, map_zero,
      AlgHom.commutes, dC]
  | add p q hp hq => simp [hp,hq,dAdd]
  | mul_X p i hp => simp [Derivation.leibniz, hv, hp, dMul, smul_eq_mul]

/-- Twelve times the Ramanujan derivation on Z[q,P,Q,R]. -/
noncomputable def ramanujanDerivation :
    Derivation ℤ (MvPolynomial (Fin 4) ℤ) (MvPolynomial (Fin 4) ℤ) :=
  let x := MvPolynomial.X (R := ℤ) (0 : Fin 4)
  let p := MvPolynomial.X (R := ℤ) (1 : Fin 4)
  let q := MvPolynomial.X (R := ℤ) (2 : Fin 4)
  let r := MvPolynomial.X (R := ℤ) (3 : Fin 4)
  (12*x) • MvPolynomial.pderiv 0 + (p^2-q) • MvPolynomial.pderiv 1 +
    (4*(p*q-r)) • MvPolynomial.pderiv 2 + (6*(p*r-q^2)) • MvPolynomial.pderiv 3

/-- Substitution of the formal Ramanujan series. -/
noncomputable def ramanujanSeries : Fin 4 → PowerSeries ℤ :=
  ![PowerSeries.X, eis 1 (-24), eis 3 240, eis 5 (-504)]

/-- Applying the polynomial derivation before substitution is exactly
twelve times the formal Euler derivative after substitution. -/
theorem ramanujan_substitution (f : MvPolynomial (Fin 4) ℤ) :
    MvPolynomial.aeval ramanujanSeries (ramanujanDerivation f) =
      12*euler (MvPolynomial.aeval ramanujanSeries f) := by
  refine derivation_substitution ramanujanDerivation (fun u : PowerSeries ℤ => 12*euler u)
    ramanujanSeries ?_ ?_ ?_ ?_ f
  · intro a
    change 12 * (PowerSeries.X * PowerSeries.derivative ℤ (PowerSeries.C a)) = 0
    simp
  · intro a b
    simp [euler,mul_add]
  · intro a b
    rw [euler, (PowerSeries.derivative ℤ).leibniz]
    simp only [smul_eq_mul,euler]
    ring
  · intro i
    obtain ⟨hP,hQ,hR⟩ := integral_ramanujan
    fin_cases i <;>
      simp [ramanujanDerivation,ramanujanSeries, MvPolynomial.pderiv_X, smul_eq_mul]
    · simp [euler]
    · exact hP.symm
    · rw [← hQ]
      ring
    · rw [← hR]
      ring

/-- The integral series 1728 times the modular discriminant. -/
noncomputable def deltaScaled : PowerSeries ℤ := (eis 3 240)^3 - (eis 5 (-504))^2

theorem deltaScaled_order : deltaScaled.order = 1 := by
  apply PowerSeries.order_eq_nat.mpr
  constructor
  · norm_num [deltaScaled, PowerSeries.coeff_one_pow, eis, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, ArithmeticFunction.sigma_one_apply]
  · intro j hj
    have e : j=0 := by omega
    subst j
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    norm_num [deltaScaled, eis]

/-- The discriminant is a Darboux polynomial for the Ramanujan vector field. -/
theorem ramanujan_discriminant :
    ramanujanDerivation
      ((MvPolynomial.X (R := ℤ) (2 : Fin 4))^3 - (MvPolynomial.X (R := ℤ) (3 : Fin 4))^2) =
    12*MvPolynomial.X (1 : Fin 4) *
      ((MvPolynomial.X (2 : Fin 4))^3 - (MvPolynomial.X (3 : Fin 4))^2) := by
  have hQ : ramanujanDerivation (MvPolynomial.X (R := ℤ) 2) =
      4*(MvPolynomial.X (1 : Fin 4)*MvPolynomial.X (2 : Fin 4)-MvPolynomial.X (3 : Fin 4)) := by
    simp [ramanujanDerivation, MvPolynomial.pderiv_X, smul_eq_mul]
  have hR : ramanujanDerivation (MvPolynomial.X (R := ℤ) 3) =
      6*(MvPolynomial.X (1 : Fin 4)*MvPolynomial.X (3 : Fin 4)-(MvPolynomial.X (2 : Fin 4))^2) := by
    simp [ramanujanDerivation, MvPolynomial.pderiv_X, smul_eq_mul]
  simp [Derivation.leibniz_pow, hQ, hR, smul_eq_mul]
  ring

theorem deltaScaled_euler : euler deltaScaled = eis 1 (-24)*deltaScaled := by
  let f : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2 ^ 3 - MvPolynomial.X 3 ^ 2
  have h := ramanujan_substitution f
  change MvPolynomial.aeval ramanujanSeries (ramanujanDerivation
    (MvPolynomial.X 2 ^ 3 - MvPolynomial.X 3 ^ 2)) = _ at h
  rw [ramanujan_discriminant] at h
  have hd : MvPolynomial.aeval ramanujanSeries f = deltaScaled := by
    simp [f,ramanujanSeries,deltaScaled]
  rw [hd] at h
  simp [ramanujanSeries] at h
  have h12 : (12 : PowerSeries ℤ) ≠ 0 := by
    intro hzero
    have hcoeff := congrArg (PowerSeries.constantCoeff (R := ℤ)) hzero
    simp only [map_ofNat,map_zero] at hcoeff
    norm_num at hcoeff
  apply mul_left_cancel₀ h12
  simpa [mul_assoc, deltaScaled] using h.symm

end

end OMA.GammaRamanujan

#print axioms OMA.GammaRamanujan.qExpansion_normalized_derivative

#print axioms OMA.GammaRamanujan.integral_ramanujan

#print axioms OMA.GammaRamanujan.ramanujan_substitution
#print axioms OMA.GammaRamanujan.deltaScaled_order
#print axioms OMA.GammaRamanujan.deltaScaled_euler
