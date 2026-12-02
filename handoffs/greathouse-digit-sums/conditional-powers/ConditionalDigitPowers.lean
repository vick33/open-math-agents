import Mathlib
open Finset Matrix
namespace ConditionalDigitPowers

/-- An integral adjugate row extracts its frequency from every real linear combination. -/
theorem adjugate_frequency {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (w : ι → ℝ) (t : ι) :
    ∑ i, (A.adjugate t i : ℝ) * (∑ j, (A i j : ℝ) * w j) = (A.det : ℝ) * w t := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  have hh : ((f.mapMatrix A).adjugate *ᵥ ((f.mapMatrix A) *ᵥ w)) t = (f.mapMatrix A).det * w t := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [← f.map_adjugate, ← f.map_det] at hh
  exact hh

/-- Collapsing the digits 1 and b in the grouped base b² cancels an arbitrary real slope. -/
theorem eliminate_slope {ι : Type*} [Fintype ι] (c j z : ι → ℤ)
    (b z₁ zB : ℤ) (g : ι → ℝ) (g₁ h : ℝ) :
    ((b:ℝ)-1) * (∑ i, (c i:ℝ) * (g i - (j i:ℝ)*h - z i)) +
      (∑ i, (c i : ℝ)*(j i : ℝ)) * ((g₁-h-z₁)-(g₁-(b:ℝ)*h-zB))
    = ((b:ℝ)-1) * (∑ i, (c i:ℝ)*g i)
        - ((((b-1)*(∑ i, c i*z i) + (∑ i, c i*j i)*(z₁-zB) : ℤ) : ℝ)) := by
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  ring

/-- A nonzero integer linear combination of scaled residuals yields the needed spectral gap. -/
theorem residual_energy {ι : Type*} [Fintype ι] (c : ι → ℤ) (u : ι → ℝ) (d : ℕ)
    (K : ℤ) (hK : K ≠ 0) (hh : (d:ℝ) * ∑ i, (c i:ℝ)*u i = K) :
    1 ≤ (d:ℝ)^2 * (∑ i, (c i:ℝ)^2) * (∑ i, (u i)^2) := by
  have hk : (1:ℤ) ≤ |K| := by have := abs_pos.mpr hK; omega
  have hkr : (1:ℝ) ≤ |(K:ℝ)| := by exact_mod_cast hk
  have hs := mul_self_le_mul_self (show (0:ℝ) ≤ 1 by norm_num) hkr
  rw [one_mul, ← sq, sq_abs, ← hh, mul_pow] at hs
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (c i:ℝ)) u
  calc 1 ≤ (d:ℝ)^2 * (∑ i, (c i:ℝ)*u i)^2 := by simpa using hs
       _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hcs (sq_nonneg (d:ℝ))

/-- Multiplication by a unit modulo d cannot kill a nontrivial residue. -/
theorem integer_separation {C a d : ℤ} (hc : IsCoprime d C) (ha : ¬d ∣ a) (k : ℤ) :
    C*a-d*k ≠ 0 := by
  intro hh
  apply ha
  exact hc.dvd_of_dvd_mul_left (show d ∣ C*a from ⟨k,by linarith⟩)


/-- The shifted critical-line integral in the fixed-character zero detector has a power saving. -/
theorem detector_contour {sigma : ℝ} (h : 937 / 1000 ≤ sigma) :
    (999 / 1000 : ℝ) * (1/2 - sigma) + (1079/2000)/2 + 1/6 < - 1/10000 := by
  linarith

/-- Both terms in Huxley's large-values bound fit the claimed near-line density exponent. -/
theorem detector_large_values {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 63/1000)
    (hv : 1079/2000 ≤ v) (hv' : v ≤ 999/1000) :
    2 * v * u ≤ (999/500)*u ∧ 1 + v*(-2+6*u) ≤ (999/500)*u := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hv') hu]
  · have hh : (0:ℝ) ≤ 2-6*u := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) hh]

/-- Exceptional-set exponent supplied by the two integrated zero-density ranges. -/
theorem detector_variance {u : ℝ} (hu : 63/1000 ≤ u) :
    (1/16 : ℝ) < (2-2*(5001/10000))*u ∧
    (1/6 ≤ u → (1/16:ℝ) < (2-(5/2)*(5001/10000))*u) := by
  constructor <;> intros <;> linarith

theorem detector_near_one : (5001/10000 : ℝ)*(1999/1000)<1 := by norm_num

/-- Multiplication of affine scores by the other slope removes the free coordinate. -/
theorem affine_determinant {R : Type*} [CommRing R] (a b c d x : R) :
    c*(a*x+b) - a*(c*x+d) = c*b-a*d := by ring

/-- Two affine conditions on one free field coordinate meet exactly when their roots agree. -/
theorem coincident_roots {F : Type*} [Field F] {a b c d : F} (ha : a ≠ 0) :
    (∃ x, a*x+b=0 ∧ c*x+d=0) ↔ c*b=a*d := by
  constructor
  · intro ⟨x,h₁,h₂⟩
    linear_combination c*h₁-a*h₂
  · intro h
    refine ⟨-b/a, ?_, ?_⟩
    · field_simp
      ring
    · field_simp
      linear_combination -h

/-- Any two independent affine forms hit any specified residues in two free field coordinates. -/
theorem two_free_coordinates {F : Type*} [Field F] {a b c d : F}
    (h : a*d-b*c ≠ 0) (u v : F) :
    ∃! z : F × F, a*z.1+b*z.2=u ∧ c*z.1+d*z.2=v := by
  refine ⟨((d*u-b*v)/(a*d-b*c),(a*v-c*u)/(a*d-b*c)), ?_, ?_⟩
  · constructor <;> dsimp <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h] <;> ring
  · intro z hz
    obtain ⟨h₁,h₂⟩ := hz
    apply Prod.ext
    · apply (eq_div_iff h).2
      linear_combination d*h₁-b*h₂
    · apply (eq_div_iff h).2
      linear_combination a*h₂-c*h₁

end ConditionalDigitPowers
#print axioms ConditionalDigitPowers.adjugate_frequency
#print axioms ConditionalDigitPowers.eliminate_slope
#print axioms ConditionalDigitPowers.residual_energy
#print axioms ConditionalDigitPowers.integer_separation
#print axioms ConditionalDigitPowers.detector_contour
#print axioms ConditionalDigitPowers.detector_large_values
#print axioms ConditionalDigitPowers.detector_variance
#print axioms ConditionalDigitPowers.detector_near_one
#print axioms ConditionalDigitPowers.affine_determinant
#print axioms ConditionalDigitPowers.coincident_roots
#print axioms ConditionalDigitPowers.two_free_coordinates
