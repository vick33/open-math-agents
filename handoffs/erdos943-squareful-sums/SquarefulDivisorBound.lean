import Mathlib
open Finset Filter
namespace OMA.SquarefulDivisor
-- Elementary divisor bound, copied from the merged proof of
-- Erdos338.erdos_338.variants.triangular.R1.H1.R1.H2, where it is credited as adapted from
-- @mattdorman, open-math-agents commit 31c7aaa8a168df5860b5e00b8ec84bb8a9d104d0, based on
-- OpenAI math commit adc7f1241b42e322a6451854ab7e4b4c146bf78a under Apache-2.0.
private theorem succ_le_geometric (r : ℝ) (hr : 1 < r) (a : ℕ) :
    (a : ℝ) + 1 ≤ (1 + (r - 1)⁻¹) * r ^ a := by
  have h₁ := a.cast_le_pow_div_sub hr
  have h₂ : (1 : ℝ) ≤ r ^ a := one_le_pow₀ hr.le
  calc
    (a : ℝ) + 1 ≤ r ^ a / (r - 1) + r ^ a := add_le_add h₁ h₂
    _ = (1 + (r - 1)⁻¹) * r ^ a := by ring

private theorem divisors_card_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let r : ℝ := (2 : ℝ) ^ ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  let c : ℝ := 1 + (r - 1)⁻¹
  have hc : 1 ≤ c := by
    have hh : 0 ≤ (r - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr.le)
    dsimp [c]
    linarith
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have ht : Tendsto (fun p : ℕ => (p : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨c ^ N, pow_pos hc0 _, ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow hε.ne']
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < N
    · rw [if_pos hsmall]
      exact (succ_le_geometric r hr _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hε.le) _)
        hc0.le)
    · rw [if_neg hsmall, one_mul]
      have hh : (n.factorization p : ℝ) + 1 ≤ (2 : ℝ) ^ n.factorization p := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n.factorization p))
      exact hh.trans (pow_le_pow_left₀ (by norm_num) (hN p (Nat.le_of_not_gt hsmall)) _)
  have hconstant : (∏ p ∈ n.primeFactors, if p < N then c else 1) ≤ c ^ N := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
    apply pow_le_pow_right₀ hc
    exact (Finset.card_le_card (show n.primeFactors.filter (fun p => p < N) ⊆
      Finset.range N from fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans
        (by rw [Finset.card_range])
  have hpowers : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) =
      (n : ℝ) ^ ε := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) ε,
      mul_comm ε, Real.rpow_natCast_mul (Nat.cast_nonneg _) _ ε]
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
      Finset.prod_le_prod (fun p _ => by positivity) hfactor
    _ = (∏ p ∈ n.primeFactors, if p < N then c else 1) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hpowers]
    _ ≤ c ^ N * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hconstant (by positivity)


open Filter

theorem divisor_exponent :
    ∃ d : ℕ → ℝ, d =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
      (n.divisors.card : ℝ) ≤ (n : ℝ) ^ d n := by
  let d := fun n : ℕ => Real.log (n.divisors.card : ℝ) / Real.log (n : ℝ)
  have basics (n : ℕ) (hn : 2 ≤ n) : 1 < (n : ℝ) ∧ 1 ≤ (n.divisors.card : ℝ) := by
    refine ⟨by exact_mod_cast (show 1<n by omega), ?_⟩
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  refine ⟨d,(Asymptotics.isLittleO_one_iff ℝ).mpr ?_,?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := ε/3
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨C, _, hC⟩ := divisors_card_le_rpow δ hδ
    have tend : Tendsto (fun n : ℕ => (n : ℝ)^δ) atTop atTop :=
      (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
    filter_upwards [tend.eventually (eventually_ge_atTop C), eventually_ge_atTop (2:ℕ)] with n hc hn
    obtain ⟨hn1, hcard⟩ := basics n hn
    have hn0 : 0 < (n : ℝ) := by linarith
    have hcard0 : 0 < (n.divisors.card : ℝ) := by linarith
    have hcap : (n.divisors.card : ℝ) ≤ (n : ℝ)^(δ+δ) := by
      rw [Real.rpow_add hn0]
      exact (hC n).trans (mul_le_mul_of_nonneg_right hc (by positivity))
    have L := Real.log_le_log hcard0 hcap
    rw [Real.log_rpow hn0] at L
    have hlog := Real.log_pos hn1
    have nonneg : 0 ≤ d n := div_nonneg (Real.log_nonneg hcard) hlog.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg nonneg]
    exact lt_of_le_of_lt ((div_le_iff₀ hlog).mpr L) (by dsimp [δ]; linarith)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    obtain ⟨hn1, hcard⟩ := basics n hn
    have hlog := Real.log_pos hn1
    have hn0 : 0 < (n : ℝ) := by linarith
    have hc : 0 < (n.divisors.card : ℝ) := by linarith
    change (n.divisors.card : ℝ) ≤ (n : ℝ)^(Real.log (n.divisors.card : ℝ) / Real.log (n : ℝ))
    rw [Real.rpow_def_of_pos hn0]
    rw [show Real.log (n : ℝ) * (Real.log (n.divisors.card : ℝ) / Real.log (n : ℝ)) = Real.log (n.divisors.card : ℝ) by field_simp, Real.exp_log hc]

#print axioms divisor_exponent
end OMA.SquarefulDivisor
