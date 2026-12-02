import Mathlib

/-! Integral coefficients of a scaled binomial root. -/

namespace OMA.RootBinomialIntegral

open PowerSeries Finset
open scoped PowerSeries BigOperators

section Coefficients

variable {R : Type*} [CommRing R]

private theorem low_coeff_pow_mem (S : Subring R) {f : R⟦X⟧} {N : ℕ}
    (hf : ∀ m < N, coeff m f ∈ S) (k : ℕ) :
    ∀ m < N, coeff m (f^k) ∈ S := by
  induction k with
  | zero =>
    intro m hm
    by_cases h : m=0 <;> simp [pow_zero, coeff_one, h]
  | succ k ih =>
    intro m hm
    rw [pow_succ, coeff_mul]
    apply S.sum_mem
    intro ab hab
    have h : ab.1+ab.2=m := by simpa using hab
    exact S.mul_mem (ih ab.1 (by omega)) (hf ab.2 (by omega))

private theorem coeff_pow_mem_of_lower (S : Subring R) {f : R⟦X⟧} {N : ℕ}
    (h0 : coeff 0 f=0) (hf : ∀ m < N, coeff m f ∈ S) {k : ℕ} (hk : 2 ≤ k) :
    coeff N (f^k) ∈ S := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2+q=q+1+1 by omega,pow_succ, coeff_mul]
  apply S.sum_mem
  intro ab hab
  have H : ab.1+ab.2=N := by simpa using hab
  by_cases ha : ab.1=0
  · rw [ha, coeff_zero_eq_constantCoeff_apply,map_pow, ← coeff_zero_eq_constantCoeff_apply,h0]
    simp
  by_cases hb : ab.2=0
  · rw [hb,h0,mul_zero]
    exact S.zero_mem
  exact S.mul_mem (low_coeff_pow_mem S hf (q+1) ab.1 (by omega)) (hf ab.2 (by omega))

/-- The higher powers in a power-series equation determine each new coefficient
from coefficients of lower degree if the series has zero constant coefficient. -/
theorem coeff_mem_of_unit_linear (S : Subring R) {f g : R⟦X⟧} (h0 : coeff 0 f=0)
    (J : Finset ℕ) (hJ : ∀ k ∈ J, 2 ≤ k) (a : ℕ → R) (ha : ∀ k ∈ J, a k ∈ S)
    (relation : f + ∑ k ∈ J,C (a k)*f^k = g) (hg : ∀ n, coeff n g ∈ S) :
    ∀ n, coeff n f ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · rw [hn,h0]
      exact S.zero_mem
    have hEq := congrArg (coeff n) relation
    simp only [map_add,map_sum,coeff_C_mul] at hEq
    have H : coeff n f = coeff n g - ∑ k ∈ J,a k * coeff n (f^k) := by
      exact eq_sub_iff_add_eq.mpr hEq
    rw [H]
    apply S.sub_mem (hg n)
    exact S.sum_mem fun k hk => S.mul_mem (ha k hk) (coeff_pow_mem_of_lower S h0 ih (hJ k hk))

end Coefficients

private theorem binomial_pow (a : ℚ) (p : ℕ) :
    (PowerSeries.binomialSeries ℚ a)^p = PowerSeries.binomialSeries ℚ ((p:ℚ)*a) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ,ih,← PowerSeries.binomialSeries_add]
    simp [add_mul]

private theorem expanded_binomial_root {p : ℕ} (hp : 1 ≤ p) (f : ℚ⟦X⟧) :
    (1+C (p:ℚ)*f)^p =
      1+C ((p:ℚ)^2)*(f+∑ j ∈ Finset.Icc 2 p, C ((p.choose j:ℚ)*(p:ℚ)^(j-2))*f^j) := by
  have hrange : Finset.range (p+1) = {0,1}∪Finset.Icc 2 p := by
    ext j
    simp only [Finset.mem_range,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_Icc]
    omega
  have hdisj : Disjoint ({0,1}:Finset ℕ) (Finset.Icc 2 p) := by
    apply Finset.disjoint_left.mpr
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
    omega
  have hcast (n : ℕ) : (n : ℚ⟦X⟧)=C (n:ℚ) := (map_natCast (C (R:=ℚ)) n).symm
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc 2 p) :
      (C (p:ℚ)*f)^j*(p.choose j : ℚ⟦X⟧) =
        C ((p:ℚ)^2)*(C ((p.choose j:ℚ)*(p:ℚ)^(j-2))*f^j) := by
    have H : (p:ℚ)^j=(p:ℚ)^2*(p:ℚ)^(j-2) := by
      nth_rw 1 [show j=2+(j-2) by have h := Finset.mem_Icc.mp hj; omega]
      rw [pow_add]
    rw [mul_pow,← map_pow,hcast,H,map_mul,map_mul]
    ring
  nth_rw 1 [add_comm]
  rw [add_pow,hrange,Finset.sum_union hdisj]
  simp only [one_pow,mul_one]
  rw [Finset.sum_pair (by decide : (0:ℕ)≠1)]
  simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,pow_one,Nat.choose_one_right]
  rw [hcast p,mul_add,Finset.mul_sum]
  have hq : C (p:ℚ)*f*C (p:ℚ)=C ((p:ℚ)^2)*f := by
    rw [map_pow]
    ring
  rw [hq]
  rw [add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  exact hterm

/-- Multiplying the n-th coefficient of the binomial p-th root by p^(2*n)
clears its denominator. -/
theorem square_scale_integral {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    ∃ z : ℤ, (p:ℚ)^(2*n)*Ring.choose (1/(p:ℚ)) n = (z:ℚ) := by
  let S : Subring ℚ := (Int.castRingHom ℚ).range
  let Y : ℚ⟦X⟧ := rescale ((p:ℚ)^2) (PowerSeries.binomialSeries ℚ ((p:ℚ)⁻¹))
  let f : ℚ⟦X⟧ := C ((p:ℚ)⁻¹)*(Y-1)
  have hP : (p:ℚ)≠0 := by exact_mod_cast (show p≠0 by omega)
  have hC : C (p:ℚ)*C ((p:ℚ)⁻¹)=1 := by rw [← map_mul,mul_inv_cancel₀ hP,map_one]
  have hf : 1+C (p:ℚ)*f=Y := by
    dsimp [f]
    rw [← mul_assoc,hC,one_mul]
    ring
  have h0 : coeff 0 f=0 := by
    simp only [f,Y,coeff_C_mul,map_sub,coeff_rescale,pow_zero,one_mul,
      PowerSeries.binomialSeries_coeff,Ring.choose_zero_right,one_smul,coeff_one,ite_true,
      sub_self,mul_zero]
  have hy_pow : Y^p=1+C ((p:ℚ)^2)*X := by
    dsimp only [Y]
    rw [← map_pow,binomial_pow,mul_inv_cancel₀ hP]
    have h1 : PowerSeries.binomialSeries ℚ (1:ℚ)=1+X := by
      simpa using PowerSeries.binomialSeries_nat (R:=ℚ) (A:=ℚ) 1
    rw [h1,map_add,map_one,rescale_X]
  let a (j : ℕ) := (p.choose j:ℚ)*(p:ℚ)^(j-2)
  have heq : f+∑ j ∈ Finset.Icc 2 p,C (a j)*f^j=X := by
    rw [← hf,expanded_binomial_root hp f] at hy_pow
    have hne : C ((p:ℚ)^2)≠0 := by
      intro hx
      have hh := congrArg constantCoeff hx
      simp [hP] at hh
    exact mul_left_cancel₀ hne (add_left_cancel hy_pow)
  have ha (j : ℕ) (_hj : j ∈ Finset.Icc 2 p) : a j ∈ S := by
    refine ⟨(p.choose j:ℤ)*(p:ℤ)^(j-2),?_⟩
    simp [a]
  have hg (j : ℕ) : coeff j (X:ℚ⟦X⟧)∈S := by
    rw [coeff_X]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  have hfint := coeff_mem_of_unit_linear S h0 (Finset.Icc 2 p)
    (fun j hj => (Finset.mem_Icc.mp hj).1) a ha heq hg
  have hcf : (p:ℚ)∈S := ⟨(p:ℤ),by simp⟩
  have hy_int : coeff n Y ∈ S := by
    rw [← hf,map_add,coeff_C_mul]
    apply S.add_mem ?_ (S.mul_mem hcf (hfint n))
    rw [coeff_one]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  obtain ⟨z,hz⟩ := hy_int
  refine ⟨z,?_⟩
  change (z:ℚ)=coeff n Y at hz
  rw [hz]
  simp [Y,one_div,pow_mul]

#print axioms square_scale_integral

end OMA.RootBinomialIntegral
