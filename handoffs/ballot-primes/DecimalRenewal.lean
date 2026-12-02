import Mathlib
open Filter Finset
open scoped Topology

namespace OMA.DecimalRenewal

/-- A summable weighted kernel preserves an exact power-law asymptotic under (one-sided)
convolution. The finite limit and the kernel may be signed. -/
theorem convolution_limit (u g : ℕ → ℝ) (a c : ℝ) (ha : 0 ≤ a)
    (hu : Summable (fun j : ℕ => |u j| * ((j:ℝ)+1)^a))
    (hg : Tendsto (fun n : ℕ => ((n:ℝ)+1)^a * g n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^a * ∑ j ∈ range (n+1), u j * g (n-j))
      atTop (𝓝 (c * ∑' j, u j)) := by
  let G (n : ℕ) := ((n:ℝ)+1)^a * g n
  let ratio (m j : ℕ) := ((m:ℝ)+j+1)/((m:ℝ)+1)
  let F (n j : ℕ) := if j ≤ n then u j * (ratio (n-j) j)^a * G (n-j) else 0
  have hG : Tendsto G atTop (𝓝 c) := hg
  obtain ⟨B,hB⟩ := (Metric.isBounded_range_of_tendsto G hG).exists_norm_le
  have hBd (n : ℕ) : |G n| ≤ B := hB _ ⟨n,rfl⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hBd 0)
  have hr_nonneg (m j) : 0 ≤ ratio m j := by dsimp [ratio]; positivity
  have hr_bound (m j) : ratio m j ≤ (j:ℝ)+1 := by
    refine (div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)).2 ?_
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) m)]
  have hr_tends (j : ℕ) : Tendsto (fun m => ratio m j) atTop (𝓝 1) := by
    simpa [ratio, add_comm, add_left_comm, add_assoc] using
      (tendsto_add_mul_div_add_mul_atTop_nhds ((j:ℝ)+1) 1 1 (d:=1) one_ne_zero)
  have single (j : ℕ) : Tendsto (fun n => F n j) atTop (𝓝 (u j*c)) := by
    have hh := ((hr_tends j).rpow_const (p:=a) (Or.inl one_ne_zero)).comp (tendsto_sub_atTop_nat j)
    have hh' := (tendsto_const_nhds (x:=u j)).mul hh |>.mul (hG.comp (tendsto_sub_atTop_nat j))
    simp only [Real.one_rpow, mul_one] at hh'
    apply hh'.congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    simp [F,hn]
  have dominated : ∀ n j, ‖F n j‖ ≤ (|u j| * ((j:ℝ)+1)^a)*B := by
    intro n j
    by_cases h : j ≤ n
    · simp only [F,h,if_true,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (hr_nonneg _ _) a)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hr_nonneg _ _) (hr_bound _ _) ha)
        (abs_nonneg _)) (hBd _) (abs_nonneg _) (by positivity)
    · simp [F,h]
      positivity
  have ht := tendsto_tsum_of_dominated_convergence (hu.mul_right B) single
    (Filter.Eventually.of_forall dominated)
  have sum_eq (n : ℕ) : ∑' j, F n j = ((n:ℝ)+1)^a * ∑ j ∈ range (n+1), u j * g (n-j) := by
    rw [tsum_eq_sum (s:=range (n+1)) (fun j hj => by
      have : ¬ j ≤ n := by simpa [Nat.lt_succ_iff] using hj
      simp [F,this]), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
    have he : (((n-j : ℕ):ℝ)+j+1) = (n:ℝ)+1 := by exact_mod_cast congrArg (·+1) (Nat.sub_add_cancel hj')
    simp only [F,hj',if_true,ratio,G,he]
    rw [Real.div_rpow (by positivity : 0 ≤ (n:ℝ)+1) (by positivity : 0 ≤ ((n-j:ℕ):ℝ)+1) a]
    field_simp [(by positivity : (((n-j:ℕ):ℝ)+1)^a ≠ 0)]
  simpa only [sum_eq, tsum_mul_right, mul_comm c] using ht

end OMA.DecimalRenewal
#print axioms OMA.DecimalRenewal.convolution_limit
