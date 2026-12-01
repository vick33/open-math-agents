import FormalConjectures.ErdosProblems.«633»
import Mathlib

/-!
Angle and scale components for Erdős problem 633 (congruent triangle tilings).
The barycentric, local angular measure, and angle-count transport sections
reuse checked code by @TheWaler from
proofs/Erdos633.exists_isSimiliCuttable_iff_ne_zero_two_three_five.lean.
The algebraic implications and the congruent-tile similarity, area, and boundary
arguments give a new formalization of Soifer's generic square criterion.
The converse construction reuses the merged square-tiling proof by @ArcaneSgtPepper.
For the full eight-case classification, see https://arxiv.org/abs/2604.03609.
-/

namespace OMA.TilingScaleAlgebra

open Matrix

theorem odd_dim_matrix_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : Odd (Fintype.card ι)) (M : Matrix ι ι ℤ) (n : ℕ)
    (hM : M * M = (n : ℤ) • (1 : Matrix ι ι ℤ)) : IsSquare n := by
  by_cases hn : n = 0
  · rw [hn]
    exact ⟨0, by simp⟩
  obtain ⟨k, hk⟩ := hd
  have hd' : Fintype.card ι = 2 * k + 1 := by omega
  have hdet : M.det ^ 2 = (n : ℤ) ^ (2 * k + 1) := by
    have h := congrArg (fun A : Matrix ι ι ℤ => A.det) hM
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, hd'] at h
    simpa only [pow_two] using h
  have hdet' : (M.det : ℚ) ^ 2 = (n : ℚ) ^ (2 * k + 1) := by exact_mod_cast hdet
  have hq : (n : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn)
  apply Rat.isSquare_natCast_iff.mp
  apply (isSquare_iff_exists_sq (n : ℚ)).mpr
  refine ⟨(M.det : ℚ) / (n : ℚ) ^ k, ?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero _ hq), hdet', ← pow_mul, pow_succ', Nat.mul_comm k 2]

private theorem matrix_zero_of_independent_kernel
    {ι : Type*} [Fintype ι] (A : Matrix ι ι ℤ) {L : ι → ℝ}
    (hind : LinearIndependent ℤ L)
    (hzero : (A.map (Int.castRingHom ℝ)).mulVec L = 0) : A = 0 := by
  ext i j
  have hz : ∑ k : ι, (A i k : ℤ) • L k = 0 := by
    have hh := congrFun hzero i
    change (∑ k : ι, (A i k : ℝ) * L k) = 0 at hh
    simpa only [← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul] using hh
  exact (Fintype.linearIndependent_iff.mp hind (fun k => A i k) hz j)

theorem square_of_integer_edge_counts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : Odd (Fintype.card ι)) (M : Matrix ι ι ℤ) {L : ι → ℝ}
    (hind : LinearIndependent ℤ L) (scale : ℝ) (n : ℕ)
    (he : (M.map (Int.castRingHom ℝ)).mulVec L = scale • L)
    (harea : scale ^ 2 = n) : IsSquare n := by
  apply odd_dim_matrix_square hd M n
  let R := M.map (Int.castRingHom ℝ)
  let A := M * M - (n : ℤ) • (1 : Matrix ι ι ℤ)
  apply sub_eq_zero.mp
  change A = 0
  apply matrix_zero_of_independent_kernel A hind
  have hr : (R * R).mulVec L = (n : ℝ) • L := by
    rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, he, smul_smul, ← pow_two, harea]
  have hmap : A.map (Int.castRingHom ℝ) =
      R * R - (n : ℝ) • (1 : Matrix ι ι ℝ) := by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply]
    change (((M * M) i j - (n : ℤ) * (1 : Matrix ι ι ℤ) i j : ℤ) : ℝ) =
      (R * R) i j - (n : ℝ) * (1 : Matrix ι ι ℝ) i j
    have hmul := Matrix.map_mul (L := M) (M := M) (f := Int.castRingHom ℝ)
    have h₁ : (((M * M) i j : ℤ) : ℝ) = (R * R) i j :=
      congrFun (congrFun hmul i) j
    rw [Int.cast_sub, Int.cast_mul, h₁, Int.cast_natCast]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [hmap, Matrix.sub_mulVec, hr, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]

theorem square_of_triangle_edge_counts (M : Matrix (Fin 3) (Fin 3) ℤ)
    {L : Fin 3 → ℝ} (hind : LinearIndependent ℤ L) (scale : ℝ) (n : ℕ)
    (he : ∀ i, ∑ j : Fin 3, (M i j : ℝ) * L j = scale * L i)
    (harea : scale ^ 2 = n) : IsSquare n := by
  apply square_of_integer_edge_counts (by decide : Odd (Fintype.card (Fin 3))) M hind scale n _ harea
  funext i
  exact he i

private theorem independent_source_of_angle_count {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℕ) {parent tile : ι → ℝ} (hind : LinearIndependent ℤ parent)
    (hangle : ∀ i, parent i = ∑ j : ι, (M i j : ℝ) * tile j) :
    LinearIndependent ℚ tile := by
  classical
  let F : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) := ((M.map (Nat.castRingHom ℚ)).transpose).mulVecLin
  have hp := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hind
  have sum_rule (g : ι → ℚ) : ∑ i : ι, g i • parent i = ∑ j : ι, F g j • tile j := by
    simp_rw [Rat.smul_def, hangle, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    change (∑ i : ι, (g i : ℝ) * ((M i j : ℝ) * tile j)) =
      ((∑ i : ι, (M i j : ℚ) * g i : ℚ) : ℝ) * tile j
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have ker (g : ι → ℚ) (hg : F g = 0) : g = 0 := by
    have hsum : ∑ i : ι, g i • parent i = 0 := by rw [sum_rule g, hg]; simp
    funext i
    exact (Fintype.linearIndependent_iff.mp hp g hsum i)
  have hinj : Function.Injective F := by
    intro f g h
    apply sub_eq_zero.mp
    apply ker
    rw [map_sub, h, sub_self]
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  apply Fintype.linearIndependent_iff.mpr
  intro g hsum i
  obtain ⟨f, hf⟩ := hsurj g
  have hz : ∑ j : ι, f j • parent j = 0 := by rw [sum_rule f, hf, hsum]
  have hf0 : f = 0 := funext (Fintype.linearIndependent_iff.mp hp f hz)
  rw [hf0, map_zero] at hf
  rw [← hf]
  rfl

private theorem positive_entry_of_sum_one {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (h : ∑ i, f i = 1) : ∃ i, f i = 1 := by
  classical
  by_contra hh
  push Not at hh
  have hz : ∀ i, f i = 0 := by
    intro i
    have hle : f i ≤ 1 := by
      rw [← h]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ _)
    have := hh i
    omega
  simp [hz] at h

private theorem only_positive_entry_of_sum_one {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (hSum : ∑ i, f i = 1) {i : ι} (hi : f i = 1) {j : ι} (hj : j ≠ i) : f j = 0 := by
  classical
  have htot := Finset.add_sum_erase (Finset.univ : Finset ι) f (Finset.mem_univ i)
  rw [hi, hSum] at htot
  have hZ : (∑ x ∈ Finset.univ.erase i, f x) = 0 := by omega
  have hle : f j ≤ ∑ x ∈ Finset.univ.erase i, f x :=
    Finset.single_le_sum (fun k _ => Nat.zero_le (f k)) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  omega

/-- If independent parent angles are assembled from tile angles, each parent corner
uses precisely one tile corner, and each type is used exactly once. -/
theorem corner_angle_counts_are_permutation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℕ) {parent tile : ι → ℝ} (hind : LinearIndependent ℤ parent)
    (hangle : ∀ i, parent i = ∑ j : ι, (M i j : ℝ) * tile j) (hpos : ∀ i, 0 < parent i)
    (hsum : ∑ i : ι, parent i = ∑ j : ι, tile j) :
    ∃ e : ι ≃ ι, (∀ i j, M i j = if j = e i then 1 else 0) ∧ ∀ i, parent i = tile (e i) := by
  classical
  have ht := independent_source_of_angle_count M hind hangle
  have column (j : ι) : ∑ i : ι, M i j = 1 := by
    let g : ι → ℚ := fun j => ((∑ i : ι, M i j : ℕ) : ℚ) - 1
    have hz : ∑ j : ι, g j • tile j = 0 := by
      have hh := hsum
      simp_rw [hangle] at hh
      rw [Finset.sum_comm] at hh
      simp only [g, Rat.smul_def, Rat.cast_sub, Rat.cast_one, Nat.cast_sum, sub_mul, one_mul,
        Finset.sum_sub_distrib]
      push_cast
      simp only [Finset.sum_mul]
      exact sub_eq_zero.mpr hh
    have hzero := (Fintype.linearIndependent_iff.mp ht g hz) j
    have hq : ((∑ i : ι, M i j : ℕ) : ℚ) = 1 := sub_eq_zero.mp hzero
    exact_mod_cast hq
  have row_pos (i : ι) : 1 ≤ ∑ j : ι, M i j := by
    by_contra hn
    have hz : ∑ j : ι, M i j = 0 := by omega
    have hm : ∀ j, M i j = 0 := fun j => (Finset.sum_eq_zero_iff_of_nonneg
      (fun r _ => Nat.zero_le (M i r))).mp hz j (Finset.mem_univ j)
    have h := hangle i
    simp [hm] at h
    exact (hpos i).ne' h
  have htotal : (∑ _i : ι, (1 : ℕ)) = ∑ i : ι, ∑ j : ι, M i j := by
    symm
    calc
      (∑ i : ι, ∑ j : ι, M i j) = ∑ j : ι, ∑ i : ι, M i j := Finset.sum_comm
      _ = ∑ _j : ι, (1 : ℕ) := Finset.sum_congr rfl (fun j _ => column j)
  have row (i : ι) : ∑ j : ι, M i j = 1 :=
    ((Finset.sum_eq_sum_iff_of_le (fun i _ => row_pos i)).mp htotal i (Finset.mem_univ i)).symm
  choose f hf using fun i => positive_entry_of_sum_one (M i) (row i)
  have hf_injective : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hz := only_positive_entry_of_sum_one (fun r => M r (f i)) (column (f i)) (hf i) (Ne.symm hne)
    rw [hij, hf j] at hz
    omega
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_injective)
  refine ⟨e, ?_, ?_⟩
  · intro i j
    change M i j = if j = f i then 1 else 0
    by_cases h : j = f i
    · simpa [h] using hf i
    · exact (only_positive_entry_of_sum_one (M i) (row i) (hf i) h).trans (if_neg h).symm
  · intro i
    rw [hangle]
    change (∑ j : ι, (M i j : ℝ) * tile j) = tile (f i)
    rw [Finset.sum_eq_single (f i)]
    · simp [hf i]
    · intro j _ hj
      rw [only_positive_entry_of_sum_one (M i) (row i) (hf i) hj, Nat.cast_zero, zero_mul]
    · simp

end OMA.TilingScaleAlgebra






namespace OMA.TilingCorner
open Affine MeasureTheory
open scoped EuclideanGeometry Similar Congruent NNReal Real Classical

private lemma affineCombination_eq_imp (T : Triangle ℝ ℝ²) {w₁ w₂ : Fin 3 → ℝ}
    (hw₁ : ∑ i, w₁ i = 1) (hw₂ : ∑ i, w₂ i = 1)
    (h : Finset.univ.affineCombination ℝ T.points w₁ =
      Finset.univ.affineCombination ℝ T.points w₂) : w₁ = w₂ := by
  have hind := T.independent.indicator_eq_of_affineCombination_eq
    Finset.univ Finset.univ w₁ w₂ hw₁ hw₂ h
  simpa using hind

private lemma mem_closedInterior_of_nonneg (T : Triangle ℝ ℝ²) {w : Fin 3 → ℝ}
    (hw : ∑ i, w i = 1) (hnn : ∀ i, 0 ≤ w i) :
    Finset.univ.affineCombination ℝ T.points w ∈ T.closedInterior := by
  rw [T.affineCombination_mem_closedInterior_iff hw]
  intro i
  rw [Fin.sum_univ_three] at hw
  have h0 := hnn 0
  have h1 := hnn 1
  have h2 := hnn 2
  refine ⟨hnn i, ?_⟩
  match i with
  | 0 => linarith
  | 1 => linarith
  | 2 => linarith

private lemma mem_interior_of_pos (T : Triangle ℝ ℝ²) {w : Fin 3 → ℝ}
    (hw : ∑ i, w i = 1) (hpos : ∀ i, 0 < w i) :
    Finset.univ.affineCombination ℝ T.points w ∈ T.interior := by
  rw [T.affineCombination_mem_interior_iff hw]
  intro i
  rw [Fin.sum_univ_three] at hw
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  refine ⟨hpos i, ?_⟩
  match i with
  | 0 => linarith
  | 1 => linarith
  | 2 => linarith

private noncomputable def mk2 (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]

@[simp] private lemma mk2_zero (x y : ℝ) : mk2 x y 0 = x := rfl
@[simp] private lemma mk2_one (x y : ℝ) : mk2 x y 1 = y := rfl

private lemma ext2 {u v : ℝ²} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> assumption

private lemma inner2 (u v : ℝ²) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq2 (u : ℝ²) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

private def cross (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma cross_cramer (u v w : ℝ²) :
    cross u v • w = cross w v • u + cross u w • v := by
  apply ext2 <;> (simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)

private lemma cross_ne_zero_of_triangle (Δ : Triangle ℝ ℝ²) :
    cross (Δ.points 1 - Δ.points 0) (Δ.points 2 - Δ.points 0) ≠ 0 := by
  intro hzero
  have hind := (affineIndependent_iff_linearIndependent_vsub ℝ Δ.points (0 : Fin 3)).mp Δ.independent
  have h10 : Δ.points 1 - Δ.points 0 ≠ 0 :=
    sub_ne_zero.mpr (Δ.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0))
  have hcoord : (Δ.points 1 - Δ.points 0) 0 ≠ 0 ∨ (Δ.points 1 - Δ.points 0) 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact h10 (ext2 h.1 h.2)
  have hex : ∃ t : ℝ, Δ.points 2 - Δ.points 0 = t • (Δ.points 1 - Δ.points 0) := by
    rcases hcoord with h0 | h1
    · refine ⟨(Δ.points 2 - Δ.points 0) 0 / (Δ.points 1 - Δ.points 0) 0, ext2 ?_ ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]
        field_simp [h0]
      · simp only [PiLp.smul_apply, smul_eq_mul]
        simp only [cross] at hzero
        field_simp [h0]
        linarith
    · refine ⟨(Δ.points 2 - Δ.points 0) 1 / (Δ.points 1 - Δ.points 0) 1, ext2 ?_ ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]
        simp only [cross] at hzero
        field_simp [h1]
        linarith
      · simp only [PiLp.smul_apply, smul_eq_mul]
        field_simp [h1]
  rcases hex with ⟨t, ht⟩
  let f : {x : Fin 3 // x ≠ 0} → ℝ := fun x =>
    if x.1 = 1 then t else -1
  have hlin : ∑ x : {x : Fin 3 // x ≠ 0}, f x • (Δ.points x.1 -ᵥ Δ.points 0) = 0 := by
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨x, hx⟩
      fin_cases x <;> simp at hx ⊢
    rw [huniv, Finset.sum_pair (by decide)]
    simp only [f, ↓reduceIte, (by decide : (2 : Fin 3) ≠ 1), vsub_eq_sub, neg_one_smul]
    rw [ht, add_neg_cancel]
  have hf := Fintype.linearIndependent_iff.mp hind f hlin ⟨2, by decide⟩
  simp only [f, (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte] at hf
  norm_num at hf

private noncomputable def bary (Δ : Triangle ℝ ℝ²) (x : ℝ²) : Fin 3 → ℝ
  | 0 => cross (Δ.points 1 - x) (Δ.points 2 - x) /
      cross (Δ.points 1 - Δ.points 0) (Δ.points 2 - Δ.points 0)
  | 1 => cross (x - Δ.points 0) (Δ.points 2 - Δ.points 0) /
      cross (Δ.points 1 - Δ.points 0) (Δ.points 2 - Δ.points 0)
  | 2 => cross (Δ.points 1 - Δ.points 0) (x - Δ.points 0) /
      cross (Δ.points 1 - Δ.points 0) (Δ.points 2 - Δ.points 0)

private lemma bary_sum (Δ : Triangle ℝ ℝ²) (x : ℝ²) : ∑ k : Fin 3, bary Δ x k = 1 := by
  have hD := cross_ne_zero_of_triangle Δ
  rw [Fin.sum_univ_three]
  simp only [bary, cross, PiLp.sub_apply] at hD ⊢
  field_simp [hD]
  ring

private lemma bary_affineCombination (Δ : Triangle ℝ ℝ²) (x : ℝ²) :
    Finset.univ.affineCombination ℝ Δ.points (bary Δ x) = x := by
  have hD := cross_ne_zero_of_triangle Δ
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (bary_sum Δ x), Fin.sum_univ_three]
  simp only [cross, PiLp.sub_apply] at hD
  apply ext2 <;>
    (simp only [bary, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul];
      field_simp [hD]; ring)

private lemma bary_unique (Δ : Triangle ℝ ℝ²) {w : Fin 3 → ℝ} (hw : ∑ k, w k = 1)
    {x : ℝ²} (hx : Finset.univ.affineCombination ℝ Δ.points w = x) : w = bary Δ x :=
  affineCombination_eq_imp Δ hw (bary_sum Δ x) (hx.trans (bary_affineCombination Δ x).symm)

private lemma mem_closedInterior_iff_bary (Δ : Triangle ℝ ℝ²) (x : ℝ²) :
    x ∈ Δ.closedInterior ↔ ∀ k : Fin 3, 0 ≤ bary Δ x k := by
  constructor
  · rintro ⟨w, hw, hwI, rfl⟩
    rw [← bary_unique Δ hw rfl]
    exact fun k => (hwI k).1
  · intro hnn
    rw [← bary_affineCombination Δ x]
    exact mem_closedInterior_of_nonneg Δ (bary_sum Δ x) hnn

private lemma mem_interior_iff_bary (Δ : Triangle ℝ ℝ²) (x : ℝ²) :
    x ∈ Δ.interior ↔ ∀ k : Fin 3, 0 < bary Δ x k := by
  constructor
  · rintro ⟨w, hw, hwI, rfl⟩
    rw [← bary_unique Δ hw rfl]
    exact fun k => (hwI k).1
  · intro hpos
    rw [← bary_affineCombination Δ x]
    exact mem_interior_of_pos Δ (bary_sum Δ x) hpos

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  omega

private lemma fin3_sum_perm (f : Fin 3 → ℝ) {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f a + f b + f c = f 0 + f 1 + f 2 := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl <;>
  rcases fin3_cases c with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | ring

private lemma bary_point (Δ : Triangle ℝ ℝ²) (k j : Fin 3) :
    bary Δ (Δ.points k) j = if j = k then 1 else 0 := by
  let w : Fin 3 → ℝ := fun i => if i = k then 1 else 0
  have hw : ∑ i : Fin 3, w i = 1 := by simp [w]
  have hcomb : Finset.univ.affineCombination ℝ Δ.points w = Δ.points k := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
    simp [w]
  exact congrFun (bary_unique Δ hw hcomb).symm j

private lemma fin3_bary_eq_point (T : Triangle ℝ ℝ²) {y : ℝ²} {c : Fin 3}
    (h1 : bary T y c = 1) (hnn : ∀ k : Fin 3, 0 ≤ bary T y k) : y = T.points c := by
  have hsum := bary_sum T y
  rw [Fin.sum_univ_three] at hsum
  have h0 : ∀ j : Fin 3, j ≠ c → bary T y j = 0 := by
    intro j hj
    rcases fin3_cases c with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first | exact absurd rfl hj | linarith [hnn 0, hnn 1, hnn 2]
  rw [← bary_affineCombination T y,
    Finset.affineCombination_eq_linear_combination _ _ _ (bary_sum T y), Fin.sum_univ_three]
  rcases fin3_cases c with rfl | rfl | rfl
  · rw [h1, h0 1 (by decide), h0 2 (by decide)]; simp
  · rw [h1, h0 0 (by decide), h0 2 (by decide)]; simp
  · rw [h1, h0 0 (by decide), h0 1 (by decide)]; simp

private lemma fin3_vec_decomp (T : Triangle ℝ ℝ²) {j a b : Fin 3}
    (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b) (y : ℝ²) :
    y - T.points j =
      bary T y a • (T.points a - T.points j) + bary T y b • (T.points b - T.points j) := by
  have hsum := bary_sum T y
  have hcomb := bary_affineCombination T y
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, Fin.sum_univ_three] at hcomb
  rw [Fin.sum_univ_three] at hsum
  conv_lhs => rw [← hcomb]
  have h0eq : bary T y 0 = 1 - bary T y 1 - bary T y 2 := by linarith
  rcases fin3_cases j with rfl | rfl | rfl <;>
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hja
    | exact absurd rfl hjb
    | exact absurd rfl hab
    | (apply ext2 <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0eq]; ring))

private lemma fin3_affine_decomp {V : Type*} [AddCommGroup V] [Module ℝ V] (p : Fin 3 → V)
    {k₀ k₁ k₂ : Fin 3} (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂)
    (w : Fin 3 → ℝ) (hw : ∑ k : Fin 3, w k = 1) :
    ∑ k : Fin 3, w k • p k = (1 - w k₁ - w k₂) • p k₀ + w k₁ • p k₁ + w k₂ • p k₂ := by
  rw [Fin.sum_univ_three] at hw ⊢
  have hk0 : w k₀ = 1 - w k₁ - w k₂ := by
    have hp := fin3_sum_perm w h01 h02 h12
    linarith
  rcases fin3_cases k₀ with rfl | rfl | rfl <;>
  rcases fin3_cases k₁ with rfl | rfl | rfl <;>
  rcases fin3_cases k₂ with rfl | rfl | rfl <;>
    first
    | exact absurd rfl h01
    | exact absurd rfl h02
    | exact absurd rfl h12
    | (rw [hk0]; try abel)

private lemma fin3_img_eq {α : Type*} [DecidableEq α] (f : Fin 3 → α) {k₀ k₁ k₂ : Fin 3}
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂) :
    Finset.univ.image f = {f k₀, f k₁, f k₂} := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    have hcases : k = k₀ ∨ k = k₁ ∨ k = k₂ := by
      rcases fin3_cases k₀ with rfl | rfl | rfl <;>
      rcases fin3_cases k₁ with rfl | rfl | rfl <;>
      rcases fin3_cases k₂ with rfl | rfl | rfl <;>
      rcases fin3_cases k with rfl | rfl | rfl <;>
        simp at h01 h02 h12 ⊢
    rcases hcases with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨k₀, rfl⟩
    · exact ⟨k₁, rfl⟩
    · exact ⟨k₂, rfl⟩

private lemma fin3_fun_eq {f g : Fin 3 → ℝ} {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : f a = g a) (hb : f b = g b) (hc : f c = g c) : f = g := by
  ext k
  have hcases : k = a ∨ k = b ∨ k = c := by
    rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases c with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
      simp at hab hac hbc ⊢
  rcases hcases with rfl | rfl | rfl <;> assumption

private lemma card_filter_pair {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (P : α → Prop) [DecidablePred P] :
    (({a, b} : Finset α).filter P).card = (if P a then 1 else 0) + (if P b then 1 else 0) := by
  by_cases ha : P a <;> by_cases hb : P b <;>
    simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, hab]

private lemma card_filter_triple {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (P : α → Prop) [DecidablePred P] :
    (({a, b, c} : Finset α).filter P).card =
      (if P a then 1 else 0) + (if P b then 1 else 0) + (if P c then 1 else 0) := by
  by_cases ha : P a <;> by_cases hb : P b <;> by_cases hc : P c <;>
    simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, hc, hab, hac, hbc]

private lemma div_pos_iff_neg {a b : ℝ} (hb : b < 0) : 0 < a / b ↔ a < 0 := by
  constructor
  · intro h
    rw [div_pos_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · exact h1
  · intro ha
    exact div_pos_of_neg_of_neg ha hb

private lemma fin3_cross_ne_zero (Δ : Triangle ℝ ℝ²) {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cross (Δ.points b - Δ.points a) (Δ.points c - Δ.points a) ≠ 0 := by
  have hD := cross_ne_zero_of_triangle Δ
  intro hcz
  apply hD
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl <;>
  rcases fin3_cases c with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl hbc
    | (simp only [cross, PiLp.sub_apply] at hcz ⊢; first | linear_combination hcz | linear_combination -hcz)

private def edgeVec (Δ : Triangle ℝ ℝ²) : Fin 3 → ℝ²
  | 0 => Δ.points 2 - Δ.points 1
  | 1 => Δ.points 0 - Δ.points 2
  | 2 => Δ.points 1 - Δ.points 0

private lemma edgeVec_ne_zero (Δ : Triangle ℝ ℝ²) (k : Fin 3) : edgeVec Δ k ≠ 0 := by
  fin_cases k <;>
    exact sub_ne_zero.mpr (Δ.independent.injective.ne (by decide))

private noncomputable def baryDir (Δ : Triangle ℝ ℝ²) (u : ℝ²) (k : Fin 3) : ℝ :=
  cross (edgeVec Δ k) u / cross (Δ.points 1 - Δ.points 0) (Δ.points 2 - Δ.points 0)

private lemma bary_add_smul (Δ : Triangle ℝ ℝ²) (p u : ℝ²) (r : ℝ) (k : Fin 3) :
    bary Δ (p + r • u) k = bary Δ p k + r * baryDir Δ u k := by
  have hD := cross_ne_zero_of_triangle Δ
  simp only [cross, PiLp.sub_apply] at hD
  fin_cases k <;>
    (simp only [bary, baryDir, edgeVec, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]; field_simp [hD]; ring)

private noncomputable def triAngle (Δ : Triangle ℝ ℝ²) : Fin 3 → ℝ
  | 0 => ∠ (Δ.points 1) (Δ.points 0) (Δ.points 2)
  | 1 => ∠ (Δ.points 2) (Δ.points 1) (Δ.points 0)
  | 2 => ∠ (Δ.points 0) (Δ.points 2) (Δ.points 1)

private lemma triAngle_sum (Δ : Triangle ℝ ℝ²) :
    triAngle Δ 0 + triAngle Δ 1 + triAngle Δ 2 = Real.pi := by
  have hne : Δ.points 1 ≠ Δ.points 0 := Δ.independent.injective.ne (by decide)
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (Δ.points 2) hne
  simp only [triAngle]
  rw [EuclideanGeometry.angle_comm (Δ.points 1) (Δ.points 0) (Δ.points 2),
    EuclideanGeometry.angle_comm (Δ.points 0) (Δ.points 2) (Δ.points 1),
    EuclideanGeometry.angle_comm (Δ.points 2) (Δ.points 1) (Δ.points 0)]
  linarith

private lemma triAngle_pos (Δ : Triangle ℝ ℝ²) (k : Fin 3) : 0 < triAngle Δ k := by
  have hnotcol : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      0 < ∠ (Δ.points a) (Δ.points b) (Δ.points c) := by
    intro a b c hab hbc hac
    have hnn : 0 ≤ ∠ (Δ.points a) (Δ.points b) (Δ.points c) := EuclideanGeometry.angle_nonneg _ _ _
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro h0
    have hcol : Collinear ℝ ({Δ.points a, Δ.points b, Δ.points c} : Set ℝ²) := by
      rw [EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
      exact Or.inr (Or.inr (Or.inl h0))
    have hset : ({Δ.points a, Δ.points b, Δ.points c} : Set ℝ²) = Set.range Δ.points := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨a, rfl⟩
        · exact ⟨b, rfl⟩
        · exact ⟨c, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;> simp at hab hbc hac ⊢
    rw [hset] at hcol
    have hnot : ¬ Collinear ℝ (Set.range Δ.points) := by
      rw [collinear_iff_of_mem (Set.mem_range_self (0 : Fin 3))]
      intro ⟨v, hv⟩
      have h1 : ∃ r₁ : ℝ, Δ.points 1 = r₁ • v +ᵥ Δ.points 0 := hv (Δ.points 1) (Set.mem_range_self 1)
      have h2 : ∃ r₂ : ℝ, Δ.points 2 = r₂ • v +ᵥ Δ.points 0 := hv (Δ.points 2) (Set.mem_range_self 2)
      rcases h1 with ⟨r₁, hr₁⟩
      rcases h2 with ⟨r₂, hr₂⟩
      have hsub1 : Δ.points 1 - Δ.points 0 = r₁ • v := by
        rw [hr₁, vadd_eq_add, add_sub_cancel_right]
      have hsub2 : Δ.points 2 - Δ.points 0 = r₂ • v := by
        rw [hr₂, vadd_eq_add, add_sub_cancel_right]
      have hcz : cross (Δ.points 1 - Δ.points 0) (Δ.points 2 - Δ.points 0) = 0 := by
        rw [hsub1, hsub2]
        simp only [cross, PiLp.smul_apply, smul_eq_mul]
        ring
      exact cross_ne_zero_of_triangle Δ hcz
    exact hnot hcol
  fin_cases k
  · exact hnotcol 1 0 2 (by decide) (by decide) (by decide)
  · exact hnotcol 2 1 0 (by decide) (by decide) (by decide)
  · exact hnotcol 0 2 1 (by decide) (by decide) (by decide)

private lemma triAngle_lt_pi (Δ : Triangle ℝ ℝ²) (k : Fin 3) : triAngle Δ k < Real.pi := by
  have hsum := triAngle_sum Δ
  have h0 := triAngle_pos Δ 0
  have h1 := triAngle_pos Δ 1
  have h2 := triAngle_pos Δ 2
  match k with
  | 0 => linarith
  | 1 => linarith
  | 2 => linarith

private noncomputable def unitVec (θ : ℝ) : ℝ² := mk2 (Real.cos θ) (Real.sin θ)

private lemma polar_rep {v : ℝ²} (hv : v ≠ 0) :
    ∃ φ : ℝ, v 0 = ‖v‖ * Real.cos φ ∧ v 1 = ‖v‖ * Real.sin φ := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hnorm : ‖z‖ = ‖v‖ := by
    have hsq1 : ‖z‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [z]
      ring
    have hsq2 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := norm_sq2 v
    nlinarith [norm_nonneg z, norm_nonneg v]
  have hz : z ≠ 0 := by
    intro h
    apply hv
    rw [← norm_eq_zero, ← hnorm, h, norm_zero]
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨z.arg, ?_, ?_⟩
  · have hc := Complex.cos_arg hz
    change Real.cos z.arg = v 0 / ‖z‖ at hc
    rw [← hnorm, hc]
    field_simp [hzn]
  · have hs := Complex.sin_arg z
    change Real.sin z.arg = v 1 / ‖z‖ at hs
    rw [← hnorm, hs]
    field_simp [hzn]

private lemma cross_unitVec_eq_sin {v : ℝ²} {φ : ℝ}
    (h0 : v 0 = ‖v‖ * Real.cos φ) (h1 : v 1 = ‖v‖ * Real.sin φ) (θ : ℝ) :
    cross v (unitVec θ) = ‖v‖ * Real.sin (θ - φ) := by
  simp only [cross, unitVec, mk2_zero, mk2_one, h0, h1, Real.sin_sub]
  ring

private lemma volume_Ico_periodic {P : ℝ → Prop}
    (hP : ∀ θ, P (θ + 2 * Real.pi) ↔ P θ)
    (hmeas : MeasurableSet {θ : ℝ | P θ}) (a : ℝ) :
    volume {θ ∈ Set.Ico 0 (2 * Real.pi) | P θ} =
      volume {θ ∈ Set.Ico a (a + 2 * Real.pi) | P θ} := by
  have hPz : ∀ k : ℤ, ∀ θ, P (θ + (k : ℝ) * (2 * Real.pi)) ↔ P θ := by
    intro k
    refine Int.induction_on k ?_ ?_ ?_
    · intro θ; simp
    · intro n ih θ
      push_cast
      simp only [Int.cast_natCast] at ih
      have : θ + ((n : ℝ) + 1) * (2 * Real.pi) = (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        ring
      rw [this, hP, ih]
    · intro n ih θ
      push_cast
      have : θ + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
          θ + (-(n : ℝ)) * (2 * Real.pi) := by ring
      rw [← hP, this]
      simpa using ih θ
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊a / (2 * Real.pi)⌋
  let b : ℝ := a - (k : ℝ) * (2 * Real.pi)
  have hb0 : 0 ≤ b := by
    dsimp [b, k]
    have hle : (⌊a / (2 * Real.pi)⌋ : ℝ) ≤ a / (2 * Real.pi) := Int.floor_le _
    have := (le_div_iff₀ h2pi).mp hle
    linarith
  have hb1 : b < 2 * Real.pi := by
    dsimp [b, k]
    have hlt : a / (2 * Real.pi) < (⌊a / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ h2pi).mp hlt
    linarith
  have hshift1 : volume {θ ∈ Set.Ico a (a + 2 * Real.pi) | P θ} =
      volume {θ ∈ Set.Ico b (b + 2 * Real.pi) | P θ} := by
    have hpre : (fun θ : ℝ => ((k : ℝ) * (2 * Real.pi)) + θ) ⁻¹'
        {θ ∈ Set.Ico a (a + 2 * Real.pi) | P θ} =
        {θ ∈ Set.Ico b (b + 2 * Real.pi) | P θ} := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        refine ⟨⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩, ?_⟩
        rw [add_comm] at hp
        exact (hPz k θ).mp hp
      · rintro ⟨⟨h1, h2⟩, hp⟩
        refine ⟨⟨by dsimp [b] at h1; linarith, by dsimp [b] at h2; linarith⟩, ?_⟩
        rw [add_comm]
        exact (hPz k θ).mpr hp
    rw [← hpre, MeasureTheory.measure_preimage_add]
  rw [hshift1]
  have hsplit1 : {θ ∈ Set.Ico 0 (2 * Real.pi) | P θ} =
      {θ ∈ Set.Ico 0 b | P θ} ∪ {θ ∈ Set.Ico b (2 * Real.pi) | P θ} := by
    ext θ
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨⟨h0, h1⟩, hp⟩
      rcases lt_or_ge θ b with hlt | hge
      · exact Or.inl ⟨⟨h0, hlt⟩, hp⟩
      · exact Or.inr ⟨⟨hge, h1⟩, hp⟩
    · rintro (⟨⟨h0, h1⟩, hp⟩ | ⟨⟨h0, h1⟩, hp⟩)
      · exact ⟨⟨h0, lt_trans h1 hb1⟩, hp⟩
      · exact ⟨⟨le_trans hb0 h0, h1⟩, hp⟩
  have hsplit2 : {θ ∈ Set.Ico b (b + 2 * Real.pi) | P θ} =
      {θ ∈ Set.Ico b (2 * Real.pi) | P θ} ∪ {θ ∈ Set.Ico (2 * Real.pi) (b + 2 * Real.pi) | P θ} := by
    ext θ
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨⟨h0, h1⟩, hp⟩
      rcases lt_or_ge θ (2 * Real.pi) with hlt | hge
      · exact Or.inl ⟨⟨h0, hlt⟩, hp⟩
      · exact Or.inr ⟨⟨hge, h1⟩, hp⟩
    · rintro (⟨⟨h0, h1⟩, hp⟩ | ⟨⟨h0, h1⟩, hp⟩)
      · exact ⟨⟨h0, by linarith⟩, hp⟩
      · exact ⟨⟨by linarith, h1⟩, hp⟩
  have hdisj1 : Disjoint {θ ∈ Set.Ico 0 b | P θ} {θ ∈ Set.Ico b (2 * Real.pi) | P θ} := by
    rw [Set.disjoint_left]
    intro θ h1 h2
    linarith [h1.1.2, h2.1.1]
  have hdisj2 : Disjoint {θ ∈ Set.Ico b (2 * Real.pi) | P θ}
      {θ ∈ Set.Ico (2 * Real.pi) (b + 2 * Real.pi) | P θ} := by
    rw [Set.disjoint_left]
    intro θ h1 h2
    linarith [h1.1.2, h2.1.1]
  have hm1 : MeasurableSet {θ ∈ Set.Ico b (2 * Real.pi) | P θ} :=
    measurableSet_Ico.inter hmeas
  have hm2 : MeasurableSet {θ ∈ Set.Ico (2 * Real.pi) (b + 2 * Real.pi) | P θ} :=
    measurableSet_Ico.inter hmeas
  have hshift2 : volume {θ ∈ Set.Ico (2 * Real.pi) (b + 2 * Real.pi) | P θ} =
      volume {θ ∈ Set.Ico 0 b | P θ} := by
    have hpre : (fun θ : ℝ => (2 * Real.pi) + θ) ⁻¹'
        {θ ∈ Set.Ico (2 * Real.pi) (b + 2 * Real.pi) | P θ} =
        {θ ∈ Set.Ico 0 b | P θ} := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        rw [add_comm] at hp
        exact (hP θ).mp hp
      · rintro ⟨⟨h1, h2⟩, hp⟩
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        rw [add_comm]
        exact (hP θ).mpr hp
    rw [← hpre, MeasureTheory.measure_preimage_add]
  rw [hsplit1, hsplit2, measure_union hdisj1 hm1, measure_union hdisj2 hm2, hshift2, add_comm]

private lemma volume_sin_zero (φ : ℝ) :
    volume {θ ∈ Set.Ico 0 (2 * Real.pi) | Real.sin (θ - φ) = 0} = 0 := by
  have hsub : {θ ∈ Set.Ico 0 (2 * Real.pi) | Real.sin (θ - φ) = 0} ⊆
      Set.range (fun k : ℤ => φ + (k : ℝ) * Real.pi) := by
    intro θ hθ
    rcases Real.sin_eq_zero_iff.mp hθ.2 with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  exact ((Set.countable_range _).mono hsub).measure_zero volume

private lemma volume_sin_pos (φ : ℝ) :
    volume {θ ∈ Set.Ico 0 (2 * Real.pi) | 0 < Real.sin (θ - φ)} = ENNReal.ofReal Real.pi := by
  have hper : ∀ θ, (0 < Real.sin (θ + 2 * Real.pi - φ)) ↔ (0 < Real.sin (θ - φ)) := by
    intro θ
    have : θ + 2 * Real.pi - φ = (θ - φ) + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi]
  have hmeas : MeasurableSet {θ : ℝ | 0 < Real.sin (θ - φ)} :=
    (isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_id.sub continuous_const))).measurableSet
  rw [volume_Ico_periodic hper hmeas φ]
  have heq : {θ ∈ Set.Ico φ (φ + 2 * Real.pi) | 0 < Real.sin (θ - φ)} =
      Set.Ioo φ (φ + Real.pi) := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hpos⟩
      refine ⟨?_, ?_⟩
      · refine lt_of_le_of_ne hlo ?_
        rintro rfl
        simp at hpos
      · by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · have : φ + Real.pi - φ = Real.pi := by ring
          rw [this, Real.sin_pi] at hpos
          exact lt_irrefl 0 hpos
        · have hsub : θ - φ = (θ - φ - Real.pi) + Real.pi := by ring
          rw [hsub, Real.sin_add_pi] at hpos
          have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ - φ - Real.pi)
            (by linarith : θ - φ - Real.pi < Real.pi)
          linarith
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨le_of_lt hlo, by linarith [Real.pi_pos]⟩, ?_⟩
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [heq, Real.volume_Ioo, add_sub_cancel_left]

private lemma volume_wedge {e₁ e₂ : ℝ²} (hpos : 0 < cross e₁ e₂) :
    volume {θ ∈ Set.Ico 0 (2 * Real.pi) |
      0 < cross e₁ (unitVec θ) ∧ 0 < cross (unitVec θ) e₂} =
      ENNReal.ofReal (InnerProductGeometry.angle e₁ e₂) := by
  have he1 : e₁ ≠ 0 := by
    intro h; rw [h] at hpos; simp [cross] at hpos
  have he2 : e₂ ≠ 0 := by
    intro h; rw [h] at hpos; simp [cross] at hpos
  have hn1 : 0 < ‖e₁‖ := norm_pos_iff.mpr he1
  have hn2 : 0 < ‖e₂‖ := norm_pos_iff.mpr he2
  obtain ⟨φ₁, h10, h11⟩ := polar_rep he1
  obtain ⟨φ₂, h20, h21⟩ := polar_rep he2
  let α : ℝ := InnerProductGeometry.angle e₁ e₂
  have hα_nn : 0 ≤ α := InnerProductGeometry.angle_nonneg e₁ e₂
  have hα_le : α ≤ Real.pi := InnerProductGeometry.angle_le_pi e₁ e₂
  have hcos : Real.cos α = Real.cos (φ₂ - φ₁) := by
    dsimp [α]
    rw [InnerProductGeometry.cos_angle, inner2, h10, h11, h20, h21, Real.cos_sub]
    field_simp [ne_of_gt hn1, ne_of_gt hn2]
  have hsin_pos : 0 < Real.sin (φ₂ - φ₁) := by
    have hcr : cross e₁ e₂ = ‖e₁‖ * ‖e₂‖ * Real.sin (φ₂ - φ₁) := by
      simp only [cross, h10, h11, h20, h21, Real.sin_sub]
      ring
    nlinarith [mul_pos hn1 hn2]
  have hsin_eq : Real.sin α = Real.sin (φ₂ - φ₁) := by
    have hsq1 := Real.sin_sq_add_cos_sq α
    have hsq2 := Real.sin_sq_add_cos_sq (φ₂ - φ₁)
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hα_nn hα_le
    rw [hcos] at hsq1
    nlinarith
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα_nn ?_
    intro h
    rw [← h, Real.sin_zero] at hsin_eq
    linarith
  have hα_lt : α < Real.pi := by
    refine lt_of_le_of_ne hα_le ?_
    intro h
    rw [h, Real.sin_pi] at hsin_eq
    linarith
  have h20' : e₂ 0 = ‖e₂‖ * Real.cos (φ₁ + α) := by
    rw [h20]
    congr 1
    rw [Real.cos_add, hcos, hsin_eq, ← Real.cos_add]
    ring_nf
  have h21' : e₂ 1 = ‖e₂‖ * Real.sin (φ₁ + α) := by
    rw [h21]
    congr 1
    rw [Real.sin_add, hcos, hsin_eq, ← Real.sin_add]
    ring_nf
  have hset : {θ ∈ Set.Ico 0 (2 * Real.pi) |
      0 < cross e₁ (unitVec θ) ∧ 0 < cross (unitVec θ) e₂} =
      {θ ∈ Set.Ico 0 (2 * Real.pi) |
        0 < Real.sin (θ - φ₁) ∧ 0 < Real.sin (φ₁ + α - θ)} := by
    ext θ
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ => and_congr ?_ ?_
    · rw [cross_unitVec_eq_sin h10 h11]
      exact mul_pos_iff_of_pos_left hn1
    · have hcr2 : cross (unitVec θ) e₂ = ‖e₂‖ * Real.sin (φ₁ + α - θ) := by
        have hswap : cross (unitVec θ) e₂ = -cross e₂ (unitVec θ) := by simp [cross]; ring
        rw [hswap, cross_unitVec_eq_sin h20' h21']
        have : φ₁ + α - θ = -(θ - (φ₁ + α)) := by ring
        rw [this, Real.sin_neg]
        ring
      rw [hcr2]
      exact mul_pos_iff_of_pos_left hn2
  rw [hset]
  have hper : ∀ θ,
      (0 < Real.sin (θ + 2 * Real.pi - φ₁) ∧ 0 < Real.sin (φ₁ + α - (θ + 2 * Real.pi))) ↔
      (0 < Real.sin (θ - φ₁) ∧ 0 < Real.sin (φ₁ + α - θ)) := by
    intro θ
    have h1 : θ + 2 * Real.pi - φ₁ = (θ - φ₁) + 2 * Real.pi := by ring
    have h2 : φ₁ + α - (θ + 2 * Real.pi) = (φ₁ + α - θ) - 2 * Real.pi := by ring
    rw [h1, h2, Real.sin_add_two_pi, Real.sin_sub_two_pi]
  have hmeas : MeasurableSet {θ : ℝ | 0 < Real.sin (θ - φ₁) ∧ 0 < Real.sin (φ₁ + α - θ)} :=
    ((isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_id.sub continuous_const))).inter
      (isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_const.sub continuous_id)))).measurableSet
  rw [volume_Ico_periodic hper hmeas φ₁]
  have heq : {θ ∈ Set.Ico φ₁ (φ₁ + 2 * Real.pi) |
      0 < Real.sin (θ - φ₁) ∧ 0 < Real.sin (φ₁ + α - θ)} = Set.Ioo φ₁ (φ₁ + α) := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hs1, hs2⟩
      have hgt : φ₁ < θ := by
        refine lt_of_le_of_ne hlo ?_
        rintro rfl
        simp at hs1
      have hltpi : θ < φ₁ + Real.pi := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt'
        · have : φ₁ + Real.pi - φ₁ = Real.pi := by ring
          rw [this, Real.sin_pi] at hs1
          exact lt_irrefl 0 hs1
        · have hsub : θ - φ₁ = (θ - φ₁ - Real.pi) + Real.pi := by ring
          rw [hsub, Real.sin_add_pi] at hs1
          have hsp := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ - φ₁ - Real.pi)
            (by linarith : θ - φ₁ - Real.pi < Real.pi)
          linarith
      refine ⟨hgt, ?_⟩
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt'
      · have : φ₁ + α - (φ₁ + α) = 0 := by ring
        rw [this, Real.sin_zero] at hs2
        exact lt_irrefl 0 hs2
      · have hsn := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith : φ₁ + α - θ < 0)
          (by linarith : -Real.pi < φ₁ + α - θ)
        linarith
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨le_of_lt hlo, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
      · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [heq, Real.volume_Ioo, add_sub_cancel_left]

private noncomputable def localAngle (Δ : Triangle ℝ ℝ²) (p : ℝ²) : ℝ :=
  if p ∉ Δ.closedInterior then 0
  else if p ∈ Δ.interior then 2 * Real.pi
  else if p = Δ.points 0 then triAngle Δ 0
  else if p = Δ.points 1 then triAngle Δ 1
  else if p = Δ.points 2 then triAngle Δ 2
  else Real.pi

private lemma localAngle_nonneg (Δ : Triangle ℝ ℝ²) (p : ℝ²) : 0 ≤ localAngle Δ p := by
  unfold localAngle
  split_ifs <;>
    first
    | exact le_refl 0
    | positivity
    | exact le_of_lt (triAngle_pos Δ _)

private def closedArc (Δ : Triangle ℝ ℝ²) (p : ℝ²) (r : ℝ) : Set ℝ :=
  {θ ∈ Set.Ico 0 (2 * Real.pi) | p + r • unitVec θ ∈ Δ.closedInterior}

private def openArc (Δ : Triangle ℝ ℝ²) (p : ℝ²) (r : ℝ) : Set ℝ :=
  {θ ∈ Set.Ico 0 (2 * Real.pi) | p + r • unitVec θ ∈ Δ.interior}

private lemma exists_radius_arc (Δ : Triangle ℝ ℝ²) (p : ℝ²) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      closedArc Δ p r =ᵐ[volume] openArc Δ p r ∧
      MeasurableSet (openArc Δ p r) ∧
      volume (openArc Δ p r) = ENNReal.ofReal (localAngle Δ p) := by
  have hD := cross_ne_zero_of_triangle Δ
  let D : ℝ := cross (Δ.points 1 - Δ.points 0) (Δ.points 2 - Δ.points 0)
  let M : ℝ := 1 +
    ((|edgeVec Δ 0 0| + |edgeVec Δ 0 1|) + (|edgeVec Δ 1 0| + |edgeVec Δ 1 1|) +
      (|edgeVec Δ 2 0| + |edgeVec Δ 2 1|)) / |D|
  have hM_pos : 0 < M := by
    have hDabs : 0 < |D| := abs_pos.mpr hD
    have hnum : 0 ≤ (|edgeVec Δ 0 0| + |edgeVec Δ 0 1|) + (|edgeVec Δ 1 0| + |edgeVec Δ 1 1|) +
        (|edgeVec Δ 2 0| + |edgeVec Δ 2 1|) := by positivity
    have := div_nonneg hnum (le_of_lt hDabs)
    linarith
  have hbaryDir_bound : ∀ (k : Fin 3) (θ : ℝ), |baryDir Δ (unitVec θ) k| ≤ M := by
    intro k θ
    have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hcr : |cross (edgeVec Δ k) (unitVec θ)| ≤ |edgeVec Δ k 0| + |edgeVec Δ k 1| := by
      simp only [cross, unitVec, mk2_zero, mk2_one]
      calc |edgeVec Δ k 0 * Real.sin θ - edgeVec Δ k 1 * Real.cos θ|
          ≤ |edgeVec Δ k 0 * Real.sin θ| + |edgeVec Δ k 1 * Real.cos θ| := abs_sub _ _
        _ = |edgeVec Δ k 0| * |Real.sin θ| + |edgeVec Δ k 1| * |Real.cos θ| := by
            rw [abs_mul, abs_mul]
        _ ≤ |edgeVec Δ k 0| * 1 + |edgeVec Δ k 1| * 1 := by
            gcongr
        _ = |edgeVec Δ k 0| + |edgeVec Δ k 1| := by ring
    have hdiv : |baryDir Δ (unitVec θ) k| ≤ (|edgeVec Δ k 0| + |edgeVec Δ k 1|) / |D| := by
      dsimp only [baryDir, D]
      rw [abs_div]
      exact div_le_div_of_nonneg_right hcr (abs_nonneg D)
    have hle : (|edgeVec Δ k 0| + |edgeVec Δ k 1|) / |D| ≤ M := by
      dsimp only [M]
      have hDabs : 0 < |D| := abs_pos.mpr hD
      have hsub : |edgeVec Δ k 0| + |edgeVec Δ k 1| ≤
          (|edgeVec Δ 0 0| + |edgeVec Δ 0 1|) + (|edgeVec Δ 1 0| + |edgeVec Δ 1 1|) +
          (|edgeVec Δ 2 0| + |edgeVec Δ 2 1|) := by
        match k with
        | 0 => linarith [abs_nonneg (edgeVec Δ 0 0), abs_nonneg (edgeVec Δ 0 1),
            abs_nonneg (edgeVec Δ 1 0), abs_nonneg (edgeVec Δ 1 1),
            abs_nonneg (edgeVec Δ 2 0), abs_nonneg (edgeVec Δ 2 1)]
        | 1 => linarith [abs_nonneg (edgeVec Δ 0 0), abs_nonneg (edgeVec Δ 0 1),
            abs_nonneg (edgeVec Δ 1 0), abs_nonneg (edgeVec Δ 1 1),
            abs_nonneg (edgeVec Δ 2 0), abs_nonneg (edgeVec Δ 2 1)]
        | 2 => linarith [abs_nonneg (edgeVec Δ 0 0), abs_nonneg (edgeVec Δ 0 1),
            abs_nonneg (edgeVec Δ 1 0), abs_nonneg (edgeVec Δ 1 1),
            abs_nonneg (edgeVec Δ 2 0), abs_nonneg (edgeVec Δ 2 1)]
      have := div_le_div_of_nonneg_right hsub (le_of_lt hDabs)
      linarith
    exact le_trans hdiv hle
  have hae_diff : ∀ r > 0, closedArc Δ p r =ᵐ[volume] openArc Δ p r := by
    intro r hr
    have hsub_open : openArc Δ p r ⊆ closedArc Δ p r := fun θ hθ =>
      ⟨hθ.1, Δ.interior_subset_closedInterior hθ.2⟩
    have hdiff_zero : volume (closedArc Δ p r \ openArc Δ p r) = 0 := by
      have hsub : closedArc Δ p r \ openArc Δ p r ⊆
          ⋃ k : Fin 3, {θ ∈ Set.Ico 0 (2 * Real.pi) | bary Δ p k + r * baryDir Δ (unitVec θ) k = 0} := by
        intro θ ⟨hc, ho⟩
        simp only [closedArc, openArc, Set.mem_ofPred_eq, mem_closedInterior_iff_bary,
          mem_interior_iff_bary] at hc ho
        have hnotall : ¬ ∀ k : Fin 3, 0 < bary Δ (p + r • unitVec θ) k := fun h => ho ⟨hc.1, h⟩
        push Not at hnotall
        rcases hnotall with ⟨k, hk⟩
        refine Set.mem_iUnion.mpr ⟨k, hc.1, ?_⟩
        have hnn := hc.2 k
        rw [bary_add_smul] at hnn hk
        linarith
      refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
      obtain ⟨φ, hφ0, hφ1⟩ := polar_rep (edgeVec_ne_zero Δ k)
      have hnorm_pos : 0 < ‖edgeVec Δ k‖ := norm_pos_iff.mpr (edgeVec_ne_zero Δ k)
      have hval_ne : r * (‖edgeVec Δ k‖ / D) ≠ 0 :=
        mul_ne_zero (ne_of_gt hr) (div_ne_zero (ne_of_gt hnorm_pos) hD)
      let c : ℝ := -(bary Δ p k) / (r * (‖edgeVec Δ k‖ / D))
      have hsubk : {θ ∈ Set.Ico 0 (2 * Real.pi) | bary Δ p k + r * baryDir Δ (unitVec θ) k = 0} ⊆
          {θ : ℝ | Real.sin (θ - φ) = c} := by
        intro θ hθ
        have heq := hθ.2
        dsimp only [baryDir, D] at heq
        rw [cross_unitVec_eq_sin hφ0 hφ1] at heq
        change Real.sin (θ - φ) = c
        dsimp only [c]
        have heq' : r * (‖edgeVec Δ k‖ / D) * Real.sin (θ - φ) = -bary Δ p k := by
          have : r * (‖edgeVec Δ k‖ * Real.sin (θ - φ) / D) =
              r * (‖edgeVec Δ k‖ / D) * Real.sin (θ - φ) := by ring
          linarith
        exact (eq_div_iff hval_ne).mpr (by linarith)
      have hcount : ({θ : ℝ | Real.sin (θ - φ) = c}).Countable := by
        have hsin_pre : {θ : ℝ | Real.sin (θ - φ) = c} ⊆
            (Set.range (fun m : ℤ => φ + Real.arcsin c + (m : ℝ) * (2 * Real.pi))) ∪
            (Set.range (fun m : ℤ => φ + Real.pi - Real.arcsin c + (m : ℝ) * (2 * Real.pi))) := by
          intro θ hθ
          have hc1 : |c| ≤ 1 := by
            rw [← hθ]
            exact Real.abs_sin_le_one _
          have hsin_eq : Real.sin (Real.arcsin c) = Real.sin (θ - φ) := by
            rw [hθ, Real.sin_arcsin (neg_le_of_abs_le hc1) (le_of_abs_le hc1)]
          rw [Real.sin_eq_sin_iff] at hsin_eq
          rcases hsin_eq with ⟨m, hm | hm⟩
          · left; exact ⟨m, by linear_combination -hm⟩
          · right; exact ⟨m, by linear_combination -hm⟩
        exact ((Set.countable_range _).union (Set.countable_range _)).mono hsin_pre
      exact (hcount.mono hsubk).measure_zero volume
    exact MeasureTheory.ae_eq_set.mpr ⟨hdiff_zero, by
      rw [Set.sdiff_eq_empty.mpr hsub_open, measure_empty]⟩
  have hmeas_open : ∀ r : ℝ, MeasurableSet (openArc Δ p r) := by
    intro r
    have heq : openArc Δ p r = Set.Ico 0 (2 * Real.pi) ∩
        ⋂ k : Fin 3, {θ : ℝ | 0 < bary Δ p k + r * baryDir Δ (unitVec θ) k} := by
      ext θ
      simp only [openArc, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        mem_interior_iff_bary, bary_add_smul]
    rw [heq]
    refine measurableSet_Ico.inter (MeasurableSet.iInter fun k => ?_)
    have hcont : Continuous (fun θ : ℝ => bary Δ p k + r * baryDir Δ (unitVec θ) k) := by
      dsimp only [baryDir, cross, unitVec, mk2_zero, mk2_one]
      fun_prop
    exact (isOpen_lt continuous_const hcont).measurableSet
  by_cases hnot : p ∉ Δ.closedInterior
  · have hnot' := hnot
    rw [mem_closedInterior_iff_bary] at hnot'
    push Not at hnot'
    rcases hnot' with ⟨k, hk⟩
    refine ⟨(-bary Δ p k) / M, div_pos (neg_pos.mpr hk) hM_pos, fun r hr hlt => ?_⟩
    refine ⟨hae_diff r hr, hmeas_open r, ?_⟩
    have hemp : openArc Δ p r = ∅ := by
      ext θ
      simp only [openArc, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
        mem_interior_iff_bary]
      intro _ hall
      have hpos := hall k
      rw [bary_add_smul] at hpos
      have hbd := hbaryDir_bound k θ
      have hmul : r * baryDir Δ (unitVec θ) k ≤ r * M :=
        mul_le_mul_of_nonneg_left (le_of_abs_le hbd) (le_of_lt hr)
      have hrM : r * M < -bary Δ p k := (lt_div_iff₀ hM_pos).mp hlt
      linarith
    rw [hemp, measure_empty]
    simp [localAngle, hnot]
  · push Not at hnot
    by_cases hint : p ∈ Δ.interior
    · rw [mem_interior_iff_bary] at hint
      let m := min (bary Δ p 0) (min (bary Δ p 1) (bary Δ p 2))
      have hm_pos : 0 < m := lt_min (hint 0) (lt_min (hint 1) (hint 2))
      refine ⟨m / M, div_pos hm_pos hM_pos, fun r hr hlt => ?_⟩
      refine ⟨hae_diff r hr, hmeas_open r, ?_⟩
      have hfull : openArc Δ p r = Set.Ico 0 (2 * Real.pi) := by
        ext θ
        simp only [openArc, Set.mem_ofPred_eq, and_iff_left_iff_imp, mem_interior_iff_bary]
        intro _ k
        rw [bary_add_smul]
        have hkm : m ≤ bary Δ p k := by
          fin_cases k
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (min_le_left _ _)
          · exact le_trans (min_le_right _ _) (min_le_right _ _)
        have hbd := hbaryDir_bound k θ
        have hmul : -(r * M) ≤ r * baryDir Δ (unitVec θ) k := by
          have := neg_le_of_abs_le hbd
          nlinarith
        have hrM : r * M < m := (lt_div_iff₀ hM_pos).mp hlt
        linarith
      rw [hfull, Real.volume_Ico, sub_zero]
      have hint' : p ∈ Δ.interior := (mem_interior_iff_bary Δ p).mpr hint
      simp [localAngle, hnot, hint']
    · have hnn : ∀ k : Fin 3, 0 ≤ bary Δ p k := (mem_closedInterior_iff_bary Δ p).mp hnot
      have hsum1 := bary_sum Δ p
      rw [Fin.sum_univ_three] at hsum1
      have hpt_iff : ∀ k : Fin 3, p = Δ.points k ↔ bary Δ p k = 1 := by
        intro k
        constructor
        · rintro rfl; simp [bary_point]
        · intro h1
          have h0 : ∀ j : Fin 3, j ≠ k → bary Δ p j = 0 := by
            intro j hj
            match k, j with
            | 0, 0 => exact absurd rfl hj
            | 0, 1 => linarith [hnn 0, hnn 1, hnn 2]
            | 0, 2 => linarith [hnn 0, hnn 1, hnn 2]
            | 1, 0 => linarith [hnn 0, hnn 1, hnn 2]
            | 1, 1 => exact absurd rfl hj
            | 1, 2 => linarith [hnn 0, hnn 1, hnn 2]
            | 2, 0 => linarith [hnn 0, hnn 1, hnn 2]
            | 2, 1 => linarith [hnn 0, hnn 1, hnn 2]
            | 2, 2 => exact absurd rfl hj
          rw [← bary_affineCombination Δ p,
            Finset.affineCombination_eq_linear_combination _ _ _ (bary_sum Δ p), Fin.sum_univ_three]
          match k with
          | 0 => rw [h1, h0 1 (by decide), h0 2 (by decide)]; simp
          | 1 => rw [h1, h0 0 (by decide), h0 2 (by decide)]; simp
          | 2 => rw [h1, h0 0 (by decide), h0 1 (by decide)]; simp
      have hvertex_case : ∀ (k₀ k₁ k₂ : Fin 3),
          k₀ ≠ k₁ → k₁ ≠ k₂ → k₀ ≠ k₂ → p = Δ.points k₀ →
          ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
            closedArc Δ p r =ᵐ[volume] openArc Δ p r ∧
            MeasurableSet (openArc Δ p r) ∧
            volume (openArc Δ p r) = ENNReal.ofReal (triAngle Δ k₀) := by
        intro k₀ k₁ k₂ h01 h12 h02 hp
        refine ⟨1 / M, div_pos one_pos hM_pos, fun r hr hlt => ?_⟩
        refine ⟨hae_diff r hr, hmeas_open r, ?_⟩
        have hb0 : bary Δ p k₀ = 1 := (hpt_iff k₀).mp hp
        have hb1 : bary Δ p k₁ = 0 := by rw [hp, bary_point]; simp [h01.symm]
        have hb2 : bary Δ p k₂ = 0 := by rw [hp, bary_point]; simp [h02.symm]
        have hopen_eq : openArc Δ p r =
            {θ ∈ Set.Ico 0 (2 * Real.pi) |
              0 < baryDir Δ (unitVec θ) k₁ ∧ 0 < baryDir Δ (unitVec θ) k₂} := by
          ext θ
          simp only [openArc, Set.mem_ofPred_eq, mem_interior_iff_bary, bary_add_smul]
          refine and_congr_right fun _ => ?_
          constructor
          · intro hall
            have h1 := hall k₁
            have h2 := hall k₂
            rw [hb1, zero_add] at h1
            rw [hb2, zero_add] at h2
            exact ⟨(mul_pos_iff_of_pos_left hr).mp h1, (mul_pos_iff_of_pos_left hr).mp h2⟩
          · rintro ⟨h1, h2⟩ k
            have hcases : k = k₀ ∨ k = k₁ ∨ k = k₂ := by
              fin_cases k₀ <;> fin_cases k₁ <;> fin_cases k₂ <;> fin_cases k <;>
                simp at h01 h12 h02 ⊢
            rcases hcases with rfl | rfl | rfl
            · rw [hb0]
              have hbd := hbaryDir_bound k θ
              have hrM : r * M < 1 := (lt_div_iff₀ hM_pos).mp hlt
              have hneg := neg_le_of_abs_le hbd
              have hmul : -(r * M) ≤ r * baryDir Δ (unitVec θ) k := by nlinarith
              linarith
            · rw [hb1, zero_add]; exact mul_pos hr h1
            · rw [hb2, zero_add]; exact mul_pos hr h2
        rw [hopen_eq]
        have hwedge_all : ∀ (u₁ u₂ : ℝ²),
            (cross u₁ u₂ = D ∧
              (∀ θ, (0 < baryDir Δ (unitVec θ) k₁ ∧ 0 < baryDir Δ (unitVec θ) k₂) ↔
                (0 < cross u₁ (unitVec θ) / D ∧ 0 < cross (unitVec θ) u₂ / D))) →
            InnerProductGeometry.angle u₁ u₂ = triAngle Δ k₀ →
            volume {θ ∈ Set.Ico 0 (2 * Real.pi) |
              0 < baryDir Δ (unitVec θ) k₁ ∧ 0 < baryDir Δ (unitVec θ) k₂} =
              ENNReal.ofReal (triAngle Δ k₀) := by
          intro u₁ u₂ ⟨hcrD, hiff⟩ hang
          rcases lt_or_gt_of_ne hD with hDneg | hDpos
          · have hcr_pos : 0 < cross u₂ u₁ := by
              have : cross u₂ u₁ = -cross u₁ u₂ := by simp [cross]; ring
              linarith
            have hset' : {θ ∈ Set.Ico 0 (2 * Real.pi) |
                0 < baryDir Δ (unitVec θ) k₁ ∧ 0 < baryDir Δ (unitVec θ) k₂} =
                {θ ∈ Set.Ico 0 (2 * Real.pi) |
                  0 < cross u₂ (unitVec θ) ∧ 0 < cross (unitVec θ) u₁} := by
              ext θ
              simp only [Set.mem_ofPred_eq]
              refine and_congr_right fun _ => ?_
              rw [hiff]
              have h1 : 0 < cross u₁ (unitVec θ) / D ↔ 0 < cross (unitVec θ) u₁ := by
                rw [div_pos_iff_neg hDneg]
                have : cross (unitVec θ) u₁ = -cross u₁ (unitVec θ) := by simp [cross]; ring
                constructor <;> intro h <;> linarith
              have h2 : 0 < cross (unitVec θ) u₂ / D ↔ 0 < cross u₂ (unitVec θ) := by
                rw [div_pos_iff_neg hDneg]
                have : cross u₂ (unitVec θ) = -cross (unitVec θ) u₂ := by simp [cross]; ring
                constructor <;> intro h <;> linarith
              rw [h1, h2, and_comm]
            rw [hset', volume_wedge hcr_pos, InnerProductGeometry.angle_comm, hang]
          · have hcr_pos : 0 < cross u₁ u₂ := hcrD.symm ▸ hDpos
            have hset' : {θ ∈ Set.Ico 0 (2 * Real.pi) |
                0 < baryDir Δ (unitVec θ) k₁ ∧ 0 < baryDir Δ (unitVec θ) k₂} =
                {θ ∈ Set.Ico 0 (2 * Real.pi) |
                  0 < cross u₁ (unitVec θ) ∧ 0 < cross (unitVec θ) u₂} := by
              ext θ
              simp only [Set.mem_ofPred_eq]
              refine and_congr_right fun _ => ?_
              rw [hiff, div_pos_iff_of_pos_right hDpos, div_pos_iff_of_pos_right hDpos]
            rw [hset', volume_wedge hcr_pos, hang]
        fin_cases k₀
        · refine hwedge_all (Δ.points 1 - Δ.points 0) (Δ.points 2 - Δ.points 0) ⟨rfl, fun θ => ?_⟩ rfl
          fin_cases k₁ <;> fin_cases k₂ <;> simp at h01 h12 h02 ⊢
          · rw [and_comm]
            refine and_congr ?_ ?_
            · rfl
            · have : cross (edgeVec Δ 1) (unitVec θ) = cross (unitVec θ) (Δ.points 2 - Δ.points 0) := by
                simp [edgeVec, cross]; ring
              dsimp [baryDir, D]; rw [this]
          · refine and_congr ?_ ?_
            · rfl
            · have : cross (edgeVec Δ 1) (unitVec θ) = cross (unitVec θ) (Δ.points 2 - Δ.points 0) := by
                simp [edgeVec, cross]; ring
              dsimp [baryDir, D]; rw [this]
        · refine hwedge_all (Δ.points 2 - Δ.points 1) (Δ.points 0 - Δ.points 1) ⟨?_, fun θ => ?_⟩ rfl
          · simp only [D, cross, PiLp.sub_apply]; ring
          · fin_cases k₁ <;> fin_cases k₂ <;> simp at h01 h12 h02 ⊢
            · refine and_congr ?_ ?_
              · rfl
              · have : cross (edgeVec Δ 2) (unitVec θ) = cross (unitVec θ) (Δ.points 0 - Δ.points 1) := by
                  simp [edgeVec, cross]; ring
                dsimp [baryDir, D]; rw [this]
            · rw [and_comm]
              refine and_congr ?_ ?_
              · rfl
              · have : cross (edgeVec Δ 2) (unitVec θ) = cross (unitVec θ) (Δ.points 0 - Δ.points 1) := by
                  simp [edgeVec, cross]; ring
                dsimp [baryDir, D]; rw [this]
        · refine hwedge_all (Δ.points 0 - Δ.points 2) (Δ.points 1 - Δ.points 2) ⟨?_, fun θ => ?_⟩ rfl
          · simp only [D, cross, PiLp.sub_apply]; ring
          · fin_cases k₁ <;> fin_cases k₂ <;> simp at h01 h12 h02 ⊢
            · rw [and_comm]
              refine and_congr ?_ ?_
              · rfl
              · have : cross (edgeVec Δ 0) (unitVec θ) = cross (unitVec θ) (Δ.points 1 - Δ.points 2) := by
                  simp [edgeVec, cross]; ring
                dsimp [baryDir, D]; rw [this]
            · refine and_congr ?_ ?_
              · rfl
              · have : cross (edgeVec Δ 0) (unitVec θ) = cross (unitVec θ) (Δ.points 1 - Δ.points 2) := by
                  simp [edgeVec, cross]; ring
                dsimp [baryDir, D]; rw [this]
      by_cases hp0 : p = Δ.points 0
      · obtain ⟨r₀, hr₀, h⟩ := hvertex_case 0 1 2 (by decide) (by decide) (by decide) hp0
        have hloc : localAngle Δ p = triAngle Δ 0 := by
          unfold localAngle; rw [if_neg (not_not.mpr hnot), if_neg hint, if_pos hp0]
        refine ⟨r₀, hr₀, fun r hr hlt => ?_⟩
        rw [hloc]; exact h r hr hlt
      · by_cases hp1 : p = Δ.points 1
        · obtain ⟨r₀, hr₀, h⟩ := hvertex_case 1 2 0 (by decide) (by decide) (by decide) hp1
          have hloc : localAngle Δ p = triAngle Δ 1 := by
            unfold localAngle; rw [if_neg (not_not.mpr hnot), if_neg hint, if_neg hp0, if_pos hp1]
          refine ⟨r₀, hr₀, fun r hr hlt => ?_⟩
          rw [hloc]; exact h r hr hlt
        · by_cases hp2 : p = Δ.points 2
          · obtain ⟨r₀, hr₀, h⟩ := hvertex_case 2 0 1 (by decide) (by decide) (by decide) hp2
            have hloc : localAngle Δ p = triAngle Δ 2 := by
              unfold localAngle
              rw [if_neg (not_not.mpr hnot), if_neg hint, if_neg hp0, if_neg hp1, if_pos hp2]
            refine ⟨r₀, hr₀, fun r hr hlt => ?_⟩
            rw [hloc]; exact h r hr hlt
          · have hlt1 : ∀ k : Fin 3, bary Δ p k < 1 := by
              intro k
              have hle : bary Δ p k ≤ 1 := by
                match k with
                | 0 => linarith [hnn 0, hnn 1, hnn 2]
                | 1 => linarith [hnn 0, hnn 1, hnn 2]
                | 2 => linarith [hnn 0, hnn 1, hnn 2]
              refine lt_of_le_of_ne hle fun h1 => ?_
              have hp := (hpt_iff k).mpr h1
              match k with
              | 0 => exact hp0 hp
              | 1 => exact hp1 hp
              | 2 => exact hp2 hp
            have hex0 : ∃ k₀ : Fin 3, bary Δ p k₀ = 0 := by
              by_contra hall
              push Not at hall
              apply hint
              rw [mem_interior_iff_bary]
              exact fun k => lt_of_le_of_ne (hnn k) (Ne.symm (hall k))
            rcases hex0 with ⟨k₀, hk₀⟩
            have hother_pos : ∀ k : Fin 3, k ≠ k₀ → 0 < bary Δ p k := by
              intro k hk
              refine lt_of_le_of_ne (hnn k) ?_
              intro h0
              have hthird : ∃ k' : Fin 3, k' ≠ k₀ ∧ k' ≠ k := by
                rcases fin3_cases k₀ with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl
                · exact absurd rfl hk
                · exact ⟨2, by decide, by decide⟩
                · exact ⟨1, by decide, by decide⟩
                · exact ⟨2, by decide, by decide⟩
                · exact absurd rfl hk
                · exact ⟨0, by decide, by decide⟩
                · exact ⟨1, by decide, by decide⟩
                · exact ⟨0, by decide, by decide⟩
                · exact absurd rfl hk
              rcases hthird with ⟨k', hk'0, hk'k⟩
              have hperm := fin3_sum_perm (bary Δ p) hk.symm hk'0.symm hk'k.symm
              have h1 : bary Δ p k' = 1 := by linarith
              exact absurd h1 (ne_of_lt (hlt1 k'))
            have hother_min : ∃ m > 0, ∀ k : Fin 3, k ≠ k₀ → m ≤ bary Δ p k := by
              fin_cases k₀
              · refine ⟨min (bary Δ p 1) (bary Δ p 2),
                  lt_min (hother_pos 1 (by decide)) (hother_pos 2 (by decide)), fun k hk => ?_⟩
                fin_cases k
                · exact absurd rfl hk
                · exact min_le_left _ _
                · exact min_le_right _ _
              · refine ⟨min (bary Δ p 0) (bary Δ p 2),
                  lt_min (hother_pos 0 (by decide)) (hother_pos 2 (by decide)), fun k hk => ?_⟩
                fin_cases k
                · exact min_le_left _ _
                · exact absurd rfl hk
                · exact min_le_right _ _
              · refine ⟨min (bary Δ p 0) (bary Δ p 1),
                  lt_min (hother_pos 0 (by decide)) (hother_pos 1 (by decide)), fun k hk => ?_⟩
                fin_cases k
                · exact min_le_left _ _
                · exact min_le_right _ _
                · exact absurd rfl hk
            rcases hother_min with ⟨m, hm_pos, hm_le⟩
            refine ⟨m / M, div_pos hm_pos hM_pos, fun r hr hlt => ?_⟩
            refine ⟨hae_diff r hr, hmeas_open r, ?_⟩
            have hopen_eq : openArc Δ p r =
                {θ ∈ Set.Ico 0 (2 * Real.pi) | 0 < baryDir Δ (unitVec θ) k₀} := by
              ext θ
              simp only [openArc, Set.mem_ofPred_eq, mem_interior_iff_bary, bary_add_smul]
              refine and_congr_right fun _ => ?_
              constructor
              · intro hall
                have h0 := hall k₀
                rw [hk₀, zero_add] at h0
                exact (mul_pos_iff_of_pos_left hr).mp h0
              · intro hpos k
                by_cases hk : k = k₀
                · subst hk; rw [hk₀, zero_add]; exact mul_pos hr hpos
                · have hbd := hbaryDir_bound k θ
                  have hrM : r * M < m := (lt_div_iff₀ hM_pos).mp hlt
                  have hkm := hm_le k hk
                  have := neg_le_of_abs_le hbd
                  nlinarith
            rw [hopen_eq]
            have hlocal : localAngle Δ p = Real.pi := by
              simp [localAngle, hnot, hint, hp0, hp1, hp2]
            rw [hlocal]
            let w : ℝ² := if 0 < D then edgeVec Δ k₀ else -(edgeVec Δ k₀)
            have hw_ne : w ≠ 0 := by
              dsimp [w]
              split_ifs
              · exact edgeVec_ne_zero Δ k₀
              · exact neg_ne_zero.mpr (edgeVec_ne_zero Δ k₀)
            have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
            obtain ⟨φ, hφ0, hφ1⟩ := polar_rep hw_ne
            have hset' : {θ ∈ Set.Ico 0 (2 * Real.pi) | 0 < baryDir Δ (unitVec θ) k₀} =
                {θ ∈ Set.Ico 0 (2 * Real.pi) | 0 < Real.sin (θ - φ)} := by
              ext θ
              simp only [Set.mem_ofPred_eq]
              refine and_congr_right fun _ => ?_
              dsimp only [baryDir, D]
              rcases lt_or_gt_of_ne hD with hDneg | hDpos
              · rw [div_pos_iff_neg hDneg]
                have hcr : cross (edgeVec Δ k₀) (unitVec θ) = -(‖w‖ * Real.sin (θ - φ)) := by
                  have hw' : w = -(edgeVec Δ k₀) := if_neg (not_lt.mpr (le_of_lt hDneg))
                  have hswap : cross (edgeVec Δ k₀) (unitVec θ) = -cross w (unitVec θ) := by
                    rw [hw']; simp [cross]; ring
                  rw [hswap, cross_unitVec_eq_sin hφ0 hφ1]
                rw [hcr, neg_lt_zero]
                exact mul_pos_iff_of_pos_left hwn
              · rw [div_pos_iff_of_pos_right hDpos]
                have hw' : w = edgeVec Δ k₀ := if_pos hDpos
                rw [← hw', cross_unitVec_eq_sin hφ0 hφ1]
                exact mul_pos_iff_of_pos_left hwn
            rw [hset', volume_sin_pos φ]

private lemma sum_localAngle_eq {n : ℕ} {T : Triangle ℝ ℝ²} {Ts : Fin n → Triangle ℝ ℝ²}
    (hdisj : Pairwise (fun i j => Disjoint (Ts i).interior (Ts j).interior))
    (hunion : ⋃ i, (Ts i).closedInterior = T.closedInterior) (p : ℝ²) :
    ∑ i : Fin n, localAngle (Ts i) p = localAngle T p := by
  obtain ⟨rT, hrT_pos, hrT⟩ := exists_radius_arc T p
  have hTi : ∀ i : Fin n, ∃ r > 0, ∀ r', 0 < r' → r' < r →
      closedArc (Ts i) p r' =ᵐ[volume] openArc (Ts i) p r' ∧
      MeasurableSet (openArc (Ts i) p r') ∧
      volume (openArc (Ts i) p r') = ENNReal.ofReal (localAngle (Ts i) p) :=
    fun i => exists_radius_arc (Ts i) p
  choose rI hrI_pos hrI using hTi
  let rmin : ℝ := (insert rT (Finset.univ.image rI)).inf' (Finset.insert_nonempty rT _) id
  have hrmin_pos : 0 < rmin := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, id_eq] at hx ⊢
    rcases hx with rfl | ⟨i, rfl⟩
    · exact hrT_pos
    · exact hrI_pos i
  let r : ℝ := rmin / 2
  have hr_pos : 0 < r := half_pos hrmin_pos
  have hr_lt_T : r < rT := by
    have hle : rmin ≤ rT := Finset.inf'_le id (Finset.mem_insert_self rT _)
    dsimp only [r]
    linarith
  have hr_lt_I : ∀ i : Fin n, r < rI i := by
    intro i
    have hle : rmin ≤ rI i := Finset.inf'_le id
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rI (Finset.mem_univ i)))
    dsimp only [r]
    linarith
  obtain ⟨haeT, -, hvolT⟩ := hrT r hr_pos hr_lt_T
  have haeI : ∀ i : Fin n, closedArc (Ts i) p r =ᵐ[volume] openArc (Ts i) p r :=
    fun i => (hrI i r hr_pos (hr_lt_I i)).1
  have hmeasI : ∀ i : Fin n, MeasurableSet (openArc (Ts i) p r) :=
    fun i => (hrI i r hr_pos (hr_lt_I i)).2.1
  have hvolI : ∀ i : Fin n, volume (openArc (Ts i) p r) = ENNReal.ofReal (localAngle (Ts i) p) :=
    fun i => (hrI i r hr_pos (hr_lt_I i)).2.2
  have hunion_arc : (⋃ i ∈ (Finset.univ : Finset (Fin n)), closedArc (Ts i) p r) =
      closedArc T p r := by
    ext θ
    simp only [closedArc, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hθ, hx⟩
      refine ⟨hθ, ?_⟩
      rw [← hunion]
      exact Set.mem_iUnion.mpr ⟨i, hx⟩
    · rintro ⟨hθ, hx⟩
      rw [← hunion] at hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      exact ⟨i, hθ, hi⟩
  have hae_union : (⋃ i ∈ (Finset.univ : Finset (Fin n)), closedArc (Ts i) p r) =ᵐ[volume]
      (⋃ i ∈ (Finset.univ : Finset (Fin n)), openArc (Ts i) p r) := by
    have hsub1 : ∀ i, closedArc (Ts i) p r =ᵐ[volume] openArc (Ts i) p r := haeI
    exact Filter.EventuallyEq.countable_bUnion (Finset.countable_toSet Finset.univ) fun i _ => hsub1 i
  have hdisj_arc : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (fun i => openArc (Ts i) p r) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro θ hi hj
    exact Set.disjoint_left.mp (hdisj hij) hi.2 hj.2
  have hvol_eq : ∑ i : Fin n, volume (openArc (Ts i) p r) = volume (openArc T p r) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj_arc (fun i _ => hmeasI i),
      ← MeasureTheory.measure_congr hae_union, hunion_arc, MeasureTheory.measure_congr haeT]
  simp_rw [hvolI] at hvol_eq
  rw [hvolT, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => localAngle_nonneg (Ts i) p)] at hvol_eq
  exact (ENNReal.ofReal_eq_ofReal_iff
    (Finset.sum_nonneg fun i _ => localAngle_nonneg (Ts i) p)
    (localAngle_nonneg T p)).mp hvol_eq

/-- The nonoriented interior angle at a vertex, using the other two vertices in cyclic order. -/
noncomputable def vertexAngle (T : Triangle ℝ ℝ²) (i : Fin 3) : ℝ :=
  ∠ (T.points (i + 1)) (T.points i) (T.points (i + 2))

private theorem vertexAngle_eq_triAngle (T : Triangle ℝ ℝ²) (i : Fin 3) :
    vertexAngle T i = triAngle T i := by
  fin_cases i <;> rfl

private theorem triAngle_permuted (T : Triangle ℝ ℝ²) {a b c : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    triAngle T b = ∠ (T.points a) (T.points b) (T.points c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | contradiction | rfl | exact EuclideanGeometry.angle_comm _ _ _

/-- A congruent triangular tiling of a parent with independent angles must use
tiles similar to the parent. The same vertex permutation works for every tile. -/
theorem angle_independent_congruent_tiles_similar {n : ℕ} (hn_pos : 0 < n) (T : Triangle ℝ ℝ²)
    (hind : LinearIndependent ℤ (vertexAngle T)) (Ts : Fin n → Triangle ℝ ℝ²)
    (hcongr : ∀ i j, (Ts i).points ≅ (Ts j).points)
    (hdisj : Pairwise (fun i j => Disjoint (Ts i).interior (Ts j).interior))
    (hunion : ⋃ i, (Ts i).closedInterior = T.closedInterior) :
    ∃ e : Fin 3 ≃ Fin 3, ∀ i : Fin n, T.points ∼ (Ts i).points ∘ e := by
  rw [show vertexAngle T = triAngle T from funext (vertexAngle_eq_triAngle T)] at hind
  let iZero : Fin n := ⟨0, hn_pos⟩
  let θ : Fin 3 → ℝ := triAngle (Ts iZero)
  have hθ_eq : ∀ (i : Fin n) (k : Fin 3), triAngle (Ts i) k = θ k := by
    intro i k
    fin_cases k
    · exact EuclideanGeometry.angle_eq_of_congruent (hcongr i iZero) 1 0 2
    · exact EuclideanGeometry.angle_eq_of_congruent (hcongr i iZero) 2 1 0
    · exact EuclideanGeometry.angle_eq_of_congruent (hcongr i iZero) 0 2 1
  have hθ_pos : ∀ k : Fin 3, 0 < θ k := fun k => triAngle_pos (Ts iZero) k
  have hθ_sum : θ 0 + θ 1 + θ 2 = Real.pi := triAngle_sum (Ts iZero)
  let vCount (p : ℝ²) (k : Fin 3) : ℕ := (Finset.univ.filter fun i : Fin n => (Ts i).points k = p).card
  let eCount (p : ℝ²) : ℕ :=
    (Finset.univ.filter fun i : Fin n =>
      p ∈ (Ts i).closedInterior ∧ p ∉ (Ts i).interior ∧ ∀ k : Fin 3, (Ts i).points k ≠ p).card
  let iCount (p : ℝ²) : ℕ := (Finset.univ.filter fun i : Fin n => p ∈ (Ts i).interior).card
  have hlocal_decomp : ∀ p : ℝ²,
      (∑ k : Fin 3, (vCount p k : ℝ) * θ k) + (eCount p : ℝ) * Real.pi +
        2 * (iCount p : ℝ) * Real.pi = localAngle T p := by
    intro p
    rw [← sum_localAngle_eq hdisj hunion p]
    have hterm : ∀ i : Fin n,
        localAngle (Ts i) p =
          (∑ k : Fin 3, if (Ts i).points k = p then θ k else 0) +
          (if p ∈ (Ts i).closedInterior ∧ p ∉ (Ts i).interior ∧ ∀ k : Fin 3, (Ts i).points k ≠ p
            then Real.pi else 0) +
          (if p ∈ (Ts i).interior then 2 * Real.pi else 0) := by
      intro i
      have hinj := (Ts i).independent.injective
      have h01 : (Ts i).points 0 ≠ (Ts i).points 1 := hinj.ne (by decide)
      have h02 : (Ts i).points 0 ≠ (Ts i).points 2 := hinj.ne (by decide)
      have h12 : (Ts i).points 1 ≠ (Ts i).points 2 := hinj.ne (by decide)
      have hpt_not_int : ∀ k : Fin 3, (Ts i).points k ∉ (Ts i).interior := by
        intro k hk
        rw [mem_interior_iff_bary] at hk
        have hother : ∃ j : Fin 3, j ≠ k := by
          fin_cases k
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
        rcases hother with ⟨j, hj⟩
        have hpos := hk j
        rw [bary_point] at hpos
        simp [hj] at hpos
      rw [Fin.sum_univ_three]
      unfold localAngle
      by_cases hcl : p ∈ (Ts i).closedInterior
      · by_cases hint : p ∈ (Ts i).interior
        · have hne : ∀ k : Fin 3, (Ts i).points k ≠ p := fun k hk => hpt_not_int k (hk.symm ▸ hint)
          simp [hcl, hint, hne 0, hne 1, hne 2]
        · by_cases hp0 : p = (Ts i).points 0
          · subst hp0
            simp [hcl, hint, h01.symm, h02.symm, hθ_eq i 0]
          · by_cases hp1 : p = (Ts i).points 1
            · subst hp1
              simp [hcl, hint, h01, h01.symm, h12.symm, hθ_eq i 1]
            · by_cases hp2 : p = (Ts i).points 2
              · subst hp2
                simp [hcl, hint, h02, h02.symm, h12, h12.symm, hθ_eq i 2]
              · have hall : ∀ k : Fin 3, (Ts i).points k ≠ p := by
                  intro k; fin_cases k <;> exact Ne.symm ‹_›
                simp [hcl, hint, hp0, hp1, hp2, Ne.symm hp0, Ne.symm hp1, Ne.symm hp2, hall]
      · have hint : p ∉ (Ts i).interior := fun h => hcl ((Ts i).interior_subset_closedInterior h)
        have hne : ∀ k : Fin 3, (Ts i).points k ≠ p := fun k hk =>
          hcl (hk ▸ (Ts i).point_mem_closedInterior k)
        simp [hcl, hint, hne 0, hne 1, hne 2]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [vCount, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul]
      · simp only [eCount, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul]
    · simp only [iCount, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      ring
  have hT_local_corner : ∀ j : Fin 3, localAngle T (T.points j) = triAngle T j := by
    intro j
    have hinj := T.independent.injective
    have hpt_not_int : T.points j ∉ T.interior := by
      rw [mem_interior_iff_bary]
      intro hall
      have hother : ∃ k : Fin 3, k ≠ j := by
        fin_cases j
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      rcases hother with ⟨k, hk⟩
      have := hall k
      rw [bary_point] at this
      simp [hk] at this
    unfold localAngle
    have hcl := T.point_mem_closedInterior j
    rcases fin3_cases j with rfl | rfl | rfl
    · simp [hcl, hpt_not_int]
    · simp [hcl, hpt_not_int, hinj.ne (by decide : (1 : Fin 3) ≠ 0)]
    · simp [hcl, hpt_not_int, hinj.ne (by decide : (2 : Fin 3) ≠ 0),
        hinj.ne (by decide : (2 : Fin 3) ≠ 1)]
  have hcorner_eq : ∀ j : Fin 3,
      eCount (T.points j) = 0 ∧ iCount (T.points j) = 0 ∧
      ∑ k : Fin 3, (vCount (T.points j) k : ℝ) * θ k = triAngle T j := by
    intro j
    have hd := hlocal_decomp (T.points j)
    rw [hT_local_corner j] at hd
    have hlt := triAngle_lt_pi T j
    have hsum_nn : 0 ≤ ∑ k : Fin 3, (vCount (T.points j) k : ℝ) * θ k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hθ_pos k))
    have he0 : eCount (T.points j) = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ (eCount (T.points j) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      have hi_nn : 0 ≤ 2 * (iCount (T.points j) : ℝ) * Real.pi := by positivity
      nlinarith [Real.pi_pos]
    have hi0 : iCount (T.points j) = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ (iCount (T.points j) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      have he_nn : 0 ≤ (eCount (T.points j) : ℝ) * Real.pi := by positivity
      nlinarith [Real.pi_pos]
    rw [he0, hi0] at hd
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] at hd
    exact ⟨he0, hi0, hd⟩
  let M : Matrix (Fin 3) (Fin 3) ℕ :=
    Matrix.of fun j k => vCount (T.points j) k
  have hb (j : Fin 3) : triAngle T j = ∑ k : Fin 3, (M j k : ℝ) * θ k :=
    (hcorner_eq j).2.2.symm
  have hsum : ∑ j : Fin 3, triAngle T j = ∑ j : Fin 3, θ j := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, triAngle_sum, hθ_sum]
  obtain ⟨e, _, he⟩ := OMA.TilingScaleAlgebra.corner_angle_counts_are_permutation
    M hind hb (triAngle_pos T) hsum
  refine ⟨e, fun i => ?_⟩
  have hnotcol : ¬ Collinear ℝ ({T.points 0, T.points 1, T.points 2} : Set ℝ²) :=
    (affineIndependent_iff_not_collinear_of_ne (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)).mp T.independent
  have hp0 : T.points = ![T.points 0, T.points 1, T.points 2] := by
    ext x; fin_cases x <;> rfl
  have hpi : (Ts i).points ∘ e = ![(Ts i).points (e 0), (Ts i).points (e 1), (Ts i).points (e 2)] := by
    ext x; fin_cases x <;> rfl
  rw [hp0, hpi]
  apply EuclideanGeometry.similar_of_angle_angle hnotcol
  · have hh := (he 1).trans (hθ_eq i (e 1)).symm
    rw [triAngle_permuted (Ts i) (e.injective.ne (by decide : (0 : Fin 3) ≠ 1))
      (e.injective.ne (by decide : (1 : Fin 3) ≠ 2))
      (e.injective.ne (by decide : (0 : Fin 3) ≠ 2))] at hh
    simpa [triAngle, EuclideanGeometry.angle_comm] using hh
  · have hh := (he 2).trans (hθ_eq i (e 2)).symm
    rw [triAngle_permuted (Ts i) (e.injective.ne (by decide : (1 : Fin 3) ≠ 2))
      (e.injective.ne (by decide : (2 : Fin 3) ≠ 0))
      (e.injective.ne (by decide : (1 : Fin 3) ≠ 0))] at hh
    simpa [triAngle, EuclideanGeometry.angle_comm] using hh

open scoped Pointwise ENNReal

private noncomputable def baryMap (T U : Triangle ℝ ℝ²) (x : ℝ²) : ℝ² :=
  Finset.univ.affineCombination ℝ U.points (bary T x)

private theorem bary_baryMap (T U : Triangle ℝ ℝ²) (x : ℝ²) :
    bary U (baryMap T U x) = bary T x :=
  (bary_unique U (bary_sum T x) rfl).symm

private theorem baryMap_inverse (T U : Triangle ℝ ℝ²) (x : ℝ²) :
    baryMap U T (baryMap T U x) = x := by
  change Finset.univ.affineCombination ℝ T.points (bary U (baryMap T U x)) = x
  rw [bary_baryMap, bary_affineCombination]

private theorem baryMap_image (T U : Triangle ℝ ℝ²) :
    baryMap T U '' T.closedInterior = U.closedInterior := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_closedInterior_iff_bary] at hy ⊢
    rw [bary_baryMap]
    exact hy
  · intro hx
    refine ⟨baryMap U T x, ?_, baryMap_inverse U T x⟩
    rw [mem_closedInterior_iff_bary] at hx ⊢
    rwa [bary_baryMap]

private theorem baryMap_distance (T U : Triangle ℝ ℝ²) (s : ℝ) (hs : 0 < s)
    (h : ∀ i j, dist (U.points i) (U.points j) = s * dist (T.points i) (T.points j))
    (x y : ℝ²) : dist (baryMap T U x) (baryMap T U y) = s * dist x y := by
  have ht := EuclideanGeometry.dist_affineCombination T.points (bary_sum T x) (bary_sum T y)
  have hu := EuclideanGeometry.dist_affineCombination U.points (bary_sum T x) (bary_sum T y)
  simp only [bary_affineCombination] at ht
  change dist (baryMap T U x) (baryMap T U y) * dist (baryMap T U x) (baryMap T U y) = _ at hu
  have hh (i j : Fin 3) : (bary T x - bary T y) i * (bary T x - bary T y) j *
      (dist (U.points i) (U.points j) * dist (U.points i) (U.points j)) =
      (s * s) * ((bary T x - bary T y) i * (bary T x - bary T y) j *
        (dist (T.points i) (T.points j) * dist (T.points i) (T.points j))) := by
    rw [h]
    ring
  simp_rw [hh, ← Finset.mul_sum] at hu
  have hsq : dist (baryMap T U x) (baryMap T U y) ^ 2 = (s * dist x y) ^ 2 := by
    rw [show (s * dist x y) ^ 2 = s * s * (dist x y * dist x y) by ring, ht, pow_two]
    rw [hu]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hEq | hNeg
  · exact hEq
  · have hnn : 0 ≤ s * dist x y := mul_nonneg hs.le dist_nonneg
    linarith [dist_nonneg (x := baryMap T U x) (y := baryMap T U y)]

private theorem volume_scaled_triangle (T U : Triangle ℝ ℝ²) (s : ℝ) (hs : 0 < s)
    (h : ∀ i j, dist (U.points i) (U.points j) = s * dist (T.points i) (T.points j)) :
    volume U.closedInterior = (‖s‖₊ ^ 2 : ℝ≥0∞) * volume T.closedInterior := by
  let f : ℝ² → ℝ² := fun x => s⁻¹ • baryMap T U x
  have hf : Isometry f := Isometry.of_dist_eq (fun x y => by
    dsimp [f]
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
      baryMap_distance T U s hs h, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul])
  have hm : U.closedInterior = s • (f '' T.closedInterior) := by
    rw [← baryMap_image T U, ← Set.image_smul, Set.image_image]
    congr 1
    funext x
    dsimp [f]
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [hm, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
  rw [Measure.euclideanHausdorffMeasure_smul₀ 2 hs.ne', hf.euclideanHausdorffMeasure_image]
  norm_cast

noncomputable def area (T : Triangle ℝ ℝ²) : ℝ :=
  (volume T.closedInterior).toReal

theorem area_scaled_triangle (T U : Triangle ℝ ℝ²) (s : ℝ) (hs : 0 < s)
    (h : ∀ i j, dist (U.points i) (U.points j) = s * dist (T.points i) (T.points j)) :
    area U = s ^ 2 * area T := by
  unfold area
  rw [volume_scaled_triangle T U s hs h, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]
  simp [Real.norm_eq_abs, abs_of_pos hs]

private theorem face_volume_zero (T : Triangle ℝ ℝ²) (i : Fin 3) :
    volume (T.faceOpposite i).closedInterior = 0 := by
  let S := T.faceOpposite i
  let A := affineSpan ℝ (Set.range S.points)
  have hA : A ≠ ⊤ := by
    intro he
    have hdim := S.independent.finrank_vectorSpan (n := 1) (by decide)
    rw [← direction_affineSpan] at hdim
    change Module.finrank ℝ A.direction = 1 at hdim
    rw [he, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hdim
    omega
  have hz : (volume : Measure ℝ²) (A : Set ℝ²) = 0 :=
    Measure.addHaar_affineSubspace _ A hA
  apply nonpos_iff_eq_zero.mp
  rw [← hz, ← S.convexHull_eq_closedInterior]
  exact measure_mono (convexHull_subset_affineSpan _)

private theorem open_triangle (T : Triangle ℝ ℝ²) : IsOpen T.interior := by
  have he : T.interior = ⋂ i : Fin 3, {x : ℝ² | 0 < bary T x i} := by
    ext x
    rw [mem_interior_iff_bary, Set.mem_iInter]
    rfl
  rw [he]
  refine isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const ?_)
  fin_cases i <;> unfold bary cross <;> fun_prop

theorem area_pos (T : Triangle ℝ ℝ²) : 0 < area T := by
  have hn : T.interior.Nonempty := by
    let w : Fin 3 → ℝ := fun _ => 1 / 3
    have hw : ∑ i, w i = 1 := by rw [Fin.sum_univ_three]; norm_num [w]
    exact ⟨_, mem_interior_of_pos T hw (fun i => by norm_num [w])⟩
  have hpos := (open_triangle T).measure_pos (volume : Measure ℝ²) hn
  have ht : (volume : Measure ℝ²) T.closedInterior ≠ ⊤ :=
    T.isCompact_closedInterior.measure_lt_top.ne
  exact ENNReal.toReal_pos (hpos.trans_le (measure_mono T.interior_subset_closedInterior)).ne' ht

private theorem area_ae_interior (T : Triangle ℝ ℝ²) :
    T.closedInterior =ᵐ[(volume : Measure ℝ²)] T.interior := by
  rw [ae_eq_set, T.closedInterior_sdiff_interior]
  exact ⟨measure_iUnion_null (face_volume_zero T), by
    rw [Set.sdiff_eq_empty.mpr T.interior_subset_closedInterior, measure_empty]⟩

theorem area_sum_of_tiles {n : ℕ} (T : Triangle ℝ ℝ²) (Ts : Fin n → Triangle ℝ ℝ²)
    (hdisj : Pairwise (fun i j => Disjoint (Ts i).interior (Ts j).interior))
    (hunion : ⋃ i, (Ts i).closedInterior = T.closedInterior) :
    area T = ∑ i : Fin n, area (Ts i) := by
  unfold area
  have hvol : volume T.closedInterior = ∑ i : Fin n, volume (Ts i).closedInterior := by
    rw [← hunion, measure_congr (Filter.EventuallyEq.countable_iUnion (fun i => area_ae_interior (Ts i)))]
    rw [measure_iUnion hdisj (fun i => (open_triangle (Ts i)).measurableSet), tsum_fintype]
    simp_rw [← measure_congr (area_ae_interior _)]
  rw [hvol, ENNReal.toReal_sum]
  exact fun i _ => (Ts i).isCompact_closedInterior.measure_lt_top.ne

/-- A congruent triangular tiling of an angle-independent parent has entrywise
edge scale equal to the inverse square root of the number of tiles. -/
theorem angle_independent_congruent_scale {n : ℕ} (hn_pos : 0 < n) (T : Triangle ℝ ℝ²)
    (hind : LinearIndependent ℤ (vertexAngle T)) (Ts : Fin n → Triangle ℝ ℝ²)
    (hcongr : ∀ i j, (Ts i).points ≅ (Ts j).points)
    (hdisj : Pairwise (fun i j => Disjoint (Ts i).interior (Ts j).interior))
    (hunion : ⋃ i, (Ts i).closedInterior = T.closedInterior) :
    ∃ (e : Fin 3 ≃ Fin 3) (scale : ℝ), 0 < scale ∧ scale ^ 2 = n ∧
      ∀ (i : Fin n) (j k : Fin 3),
        scale * dist ((Ts i).points (e j)) ((Ts i).points (e k)) = dist (T.points j) (T.points k) := by
  obtain ⟨e, he⟩ := angle_independent_congruent_tiles_similar hn_pos T hind Ts hcongr hdisj hunion
  let iZero : Fin n := ⟨0, hn_pos⟩
  obtain ⟨r, hr, hratio⟩ := (he iZero).symm.exists_dist_eq
  have hrR : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hrat (i : Fin n) (j k : Fin 3) :
      dist ((Ts i).points (e j)) ((Ts i).points (e k)) = (r : ℝ) * dist (T.points j) (T.points k) := by
    rw [(hcongr i iZero).dist_eq]
    exact hratio j k
  have htile (i : Fin n) : area (Ts i) = (r : ℝ) ^ 2 * area T := by
    let U := (Ts i).reindex e.symm
    have hh := area_scaled_triangle T U (r : ℝ) hrR (by
      intro j k
      simp only [U, Affine.Simplex.reindex_points, Equiv.symm_symm, Function.comp_apply]
      exact hrat i j k)
    simpa [U, area, Affine.Simplex.closedInterior_reindex] using hh
  have ha := area_sum_of_tiles T Ts hdisj hunion
  simp_rw [htile] at ha
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ha
  have hv : (n : ℝ) * (r : ℝ) ^ 2 = 1 := by
    apply mul_right_cancel₀ (area_pos T).ne'
    rw [mul_assoc, ← ha, one_mul]
  refine ⟨e, (r : ℝ)⁻¹, inv_pos.mpr hrR, ?_, ?_⟩
  · rw [inv_pow]
    apply inv_eq_of_mul_eq_one_left
    exact hv
  · intro i j k
    rw [hrat, ← mul_assoc, inv_mul_cancel₀ hrR.ne', one_mul]

private def sideA : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

private def sideB : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 0
  | 2 => 1

private def sideWeights (c : Fin 3) (t : ℝ) : Fin 3 → ℝ :=
  match c with
  | 0 => ![0, 1 - t, t]
  | 1 => ![t, 0, 1 - t]
  | 2 => ![1 - t, t, 0]

private theorem sideWeights_sum (c : Fin 3) (t : ℝ) : ∑ j : Fin 3, sideWeights c t j = 1 := by
  fin_cases c <;> simp [Fin.sum_univ_three, sideWeights]

private noncomputable def sidePoint (T : Triangle ℝ ℝ²) (c : Fin 3) (t : ℝ) : ℝ² :=
  Finset.univ.affineCombination ℝ T.points (sideWeights c t)

private theorem sidePoint_linear (T : Triangle ℝ ℝ²) (c : Fin 3) (t : ℝ) :
    sidePoint T c t = (1 - t) • T.points (sideA c) + t • T.points (sideB c) := by
  unfold sidePoint
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (sideWeights_sum c t)]
  fin_cases c <;> simp [Fin.sum_univ_three, sideWeights, sideA, sideB, add_comm]

private theorem bary_sidePoint (T : Triangle ℝ ℝ²) (c : Fin 3) (t : ℝ) :
    bary T (sidePoint T c t) = sideWeights c t :=
  (bary_unique T (sideWeights_sum c t) rfl).symm

private theorem sideCoordinate (T : Triangle ℝ ℝ²) (c : Fin 3) (t : ℝ) :
    bary T (sidePoint T c t) (sideB c) = t := by
  rw [bary_sidePoint]
  fin_cases c <;> rfl

private theorem sidePoint_injective (T : Triangle ℝ ℝ²) (c : Fin 3) :
    Function.Injective (sidePoint T c) := by
  intro u v huv
  simpa only [sideCoordinate] using congrArg (fun x => bary T x (sideB c)) huv

private theorem bary_zero_on_side (T : Triangle ℝ ℝ²) (c : Fin 3) (t : ℝ) :
    bary T (sidePoint T c t) c = 0 := by
  rw [bary_sidePoint]
  fin_cases c <;> rfl

private theorem sidePoint_closedInterior (T : Triangle ℝ ℝ²) (c : Fin 3)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : sidePoint T c t ∈ T.closedInterior := by
  rw [mem_closedInterior_iff_bary, bary_sidePoint]
  intro j
  fin_cases c <;> fin_cases j <;> simp [sideWeights] <;> linarith [ht.1, ht.2]

private theorem sidePoint_localAngle (T : Triangle ℝ ℝ²) (c : Fin 3)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : localAngle T (sidePoint T c t) = Real.pi := by
  have hc := sidePoint_closedInterior T c (Set.Ioo_subset_Icc_self ht)
  have hn : sidePoint T c t ∉ T.interior := by
    intro ht
    have hh := (mem_interior_iff_bary T _).mp ht c
    rw [bary_zero_on_side] at hh
    exact (lt_irrefl _ hh)
  have hv : ∀ j, sidePoint T c t ≠ T.points j := by
    intro j he
    have hh := congrArg (fun x => bary T x (sideB c)) he
    simp only [sideCoordinate, bary_point] at hh
    split_ifs at hh <;> linarith [ht.1, ht.2]
  simp [localAngle, hc, hn, hv]

private theorem recover_sidePoint (T : Triangle ℝ ℝ²) (c : Fin 3) (x : ℝ²)
    (hx : bary T x c = 0) : sidePoint T c (bary T x (sideB c)) = x := by
  have hs := bary_sum T x
  rw [Fin.sum_univ_three] at hs
  have hw : sideWeights c (bary T x (sideB c)) = bary T x := by
    funext j
    fin_cases c
    · have h0 : bary T x 0 = 0 := hx
      have h1 : 1 - bary T x 2 = bary T x 1 := by linarith
      fin_cases j <;> first | exact h0.symm | exact h1 | rfl
    · have h0 : bary T x 1 = 0 := hx
      have h1 : 1 - bary T x 0 = bary T x 2 := by linarith
      fin_cases j <;> first | exact h0.symm | exact h1 | rfl
    · have h0 : bary T x 2 = 0 := hx
      have h1 : 1 - bary T x 1 = bary T x 0 := by linarith
      fin_cases j <;> first | exact h0.symm | exact h1 | rfl
  rw [sidePoint, hw, bary_affineCombination]

private theorem sidePoint_distance (T : Triangle ℝ ℝ²) (c : Fin 3) (u v : ℝ) :
    dist (sidePoint T c u) (sidePoint T c v) =
      |u - v| * dist (T.points (sideA c)) (T.points (sideB c)) := by
  rw [dist_eq_norm, sidePoint_linear, sidePoint_linear]
  have h : (1 - u) • T.points (sideA c) + u • T.points (sideB c) -
      ((1 - v) • T.points (sideA c) + v • T.points (sideB c)) =
        (u - v) • (T.points (sideB c) - T.points (sideA c)) := by
    apply ext2 <;> simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  rw [h, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm (T.points (sideB c))]

private theorem sidePoint_affine (T : Triangle ℝ ℝ²) (c : Fin 3) (u v t : ℝ) :
    sidePoint T c ((1 - t) * u + t * v) =
      (1 - t) • sidePoint T c u + t • sidePoint T c v := by
  repeat rw [sidePoint_linear]
  apply ext2 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem bary_affine (T : Triangle ℝ ℝ²) (k : Fin 3) (x y : ℝ²) (t : ℝ) :
    bary T ((1 - t) • x + t • y) k =
      (1 - t) * bary T x k + t * bary T y k := by
  have hD := cross_ne_zero_of_triangle T
  simp only [cross, PiLp.sub_apply] at hD
  fin_cases k <;>
    (simp only [bary, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul];
      field_simp [hD]; ring)

private theorem real_open_interval_parameter {u v z : ℝ} (h : u ≠ v) :
    z ∈ Set.Ioo (min u v) (max u v) ↔
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) * u + t * v = z := by
  have ordered {u v : ℝ} (hu : u < v) :
      z ∈ Set.Ioo u v ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) * u + t * v = z := by
    constructor
    · intro hz
      have hd : 0 < v - u := sub_pos.mpr hu
      refine ⟨(z - u) / (v - u),
        ⟨div_pos (sub_pos.mpr hz.1) hd, (div_lt_one hd).mpr (by linarith [hz.2])⟩, ?_⟩
      field_simp [hd.ne']
      ring
    · rintro ⟨t, ht, rfl⟩
      have h₁ := mul_pos ht.1 (sub_pos.mpr hu)
      have h₂ := mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hu)
      exact ⟨by nlinarith, by nlinarith⟩
  rcases lt_or_gt_of_ne h with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    exact ordered h
  · rw [min_eq_right h.le, max_eq_left h.le, ordered h]
    constructor
    · rintro ⟨t, ht, he⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by linarith⟩
    · rintro ⟨t, ht, he⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by linarith⟩

private theorem edge_interval_as_sidePoint (T U : Triangle ℝ ℝ²) (c j : Fin 3) (z : ℝ)
    (ha : bary T (U.points (sideA j)) c = 0) (hb : bary T (U.points (sideB j)) c = 0) :
    let a := bary T (U.points (sideA j)) (sideB c)
    let b := bary T (U.points (sideB j)) (sideB c)
    z ∈ Set.Ioo (min a b) (max a b) ↔
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, sidePoint U j t = sidePoint T c z := by
  dsimp only
  let a := bary T (U.points (sideA j)) (sideB c)
  let b := bary T (U.points (sideB j)) (sideB c)
  have h₁ : sidePoint T c a = U.points (sideA j) := recover_sidePoint T c _ ha
  have h₂ : sidePoint T c b = U.points (sideB j) := recover_sidePoint T c _ hb
  have hab : a ≠ b := by
    intro he
    rw [he, h₂] at h₁
    exact U.independent.injective.ne (by fin_cases j <;> decide : sideB j ≠ sideA j) h₁
  rw [real_open_interval_parameter hab]
  have he (t : ℝ) :
      sidePoint U j t = sidePoint T c ((1 - t) * a + t * b) := by
    rw [sidePoint_linear, sidePoint_affine, h₁, h₂]
  simp only [he, sidePoint_injective T c |>.eq_iff]

private theorem bary_mem_Icc (T : Triangle ℝ ℝ²) {x : ℝ²} (hx : x ∈ T.closedInterior)
    (j : Fin 3) : bary T x j ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨w, hw, hwi, he⟩ := hx
  rw [← bary_unique T hw he]
  exact hwi j

private theorem positive_other_sideWeights {c j : Fin 3} (hn : j ≠ c) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < sideWeights c t j := by
  fin_cases c <;> fin_cases j <;> first | contradiction | (simp [sideWeights]; linarith [ht.1, ht.2])

private theorem open_side_of_nonvertex (T : Triangle ℝ ℝ²) {x : ℝ²}
    (hcl : x ∈ T.closedInterior) (hno : x ∉ T.interior)
    (hnv : ∀ j, x ≠ T.points j) :
    ∃ (j : Fin 3) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 ∧ sidePoint T j t = x := by
  have he : ∃ j, bary T x j = 0 := by
    by_contra hn
    push Not at hn
    exact hno ((mem_interior_iff_bary T x).mpr fun j =>
      lt_of_le_of_ne (bary_mem_Icc T hcl j).1 (Ne.symm (hn j)))
  obtain ⟨j, hj⟩ := he
  let t := bary T x (sideB j)
  have ht := bary_mem_Icc T hcl (sideB j)
  have he := recover_sidePoint T j x hj
  change sidePoint T j t = x at he
  have h0 : t ≠ 0 := fun h => hnv _ (by simpa [sidePoint_linear, h] using he.symm)
  have h1 : t ≠ 1 := fun h => hnv _ (by simpa [sidePoint_linear, h] using he.symm)
  exact ⟨j, t, ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩, he⟩

private def edgeOnSide (T U : Triangle ℝ ℝ²) (c j : Fin 3) : Prop :=
  bary T (U.points (sideA j)) c = 0 ∧ bary T (U.points (sideB j)) c = 0

private noncomputable def boundaryInterval (T U : Triangle ℝ ℝ²) (c j : Fin 3) : Set ℝ := by
  classical
  exact if edgeOnSide T U c j then
    Set.Ioo (min (bary T (U.points (sideA j)) (sideB c)) (bary T (U.points (sideB j)) (sideB c)))
      (max (bary T (U.points (sideA j)) (sideB c)) (bary T (U.points (sideB j)) (sideB c)))
    else ∅

private theorem boundaryInterval_mem (T U : Triangle ℝ ℝ²) (c j : Fin 3) {z : ℝ} :
    z ∈ boundaryInterval T U c j ↔
      edgeOnSide T U c j ∧ ∃ t ∈ Set.Ioo (0 : ℝ) 1, sidePoint U j t = sidePoint T c z := by
  classical
  unfold boundaryInterval
  split_ifs with h
  · have he := edge_interval_as_sidePoint T U c j z h.1 h.2
    dsimp only at he
    rw [he, and_iff_right h]
  · simp [h]

private theorem boundaryInterval_subset (T U : Triangle ℝ ℝ²) (c j : Fin 3)
    (hU : U.closedInterior ⊆ T.closedInterior) :
    boundaryInterval T U c j ⊆ Set.Ioo 0 1 := by
  classical
  intro z hz
  have ha := bary_mem_Icc T (hU (U.point_mem_closedInterior (sideA j))) (sideB c)
  have hb := bary_mem_Icc T (hU (U.point_mem_closedInterior (sideB j))) (sideB c)
  unfold boundaryInterval at hz
  split_ifs at hz with h
  · exact ⟨(le_min ha.1 hb.1).trans_lt hz.1, hz.2.trans_le (max_le ha.2 hb.2)⟩
  · exact hz.elim

private theorem edge_endpoints_lie_on_parent_side (T U : Triangle ℝ ℝ²) (c j : Fin 3)
    (hU : U.closedInterior ⊆ T.closedInterior) {z t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (he : sidePoint U j t = sidePoint T c z) :
    edgeOnSide T U c j := by
  have h0 := bary_zero_on_side T c z
  rw [← he, sidePoint_linear, bary_affine] at h0
  have ha := (bary_mem_Icc T (hU (U.point_mem_closedInterior (sideA j))) c).1
  have hb := (bary_mem_Icc T (hU (U.point_mem_closedInterior (sideB j))) c).1
  have hta : 0 < 1 - t := sub_pos.mpr ht.2
  have htb := ht.1
  unfold edgeOnSide
  constructor
  · by_contra h
    have := mul_pos hta (lt_of_le_of_ne ha (Ne.symm h))
    have := mul_nonneg htb.le hb
    linarith
  · by_contra h
    have := mul_nonneg hta.le ha
    have := mul_pos htb (lt_of_le_of_ne hb (Ne.symm h))
    linarith

private theorem boundaryInterval_length_times_side (T U : Triangle ℝ ℝ²) (c j : Fin 3) :
    (volume (boundaryInterval T U c j)).toReal * dist (T.points (sideA c)) (T.points (sideB c)) =
      if edgeOnSide T U c j then dist (U.points (sideA j)) (U.points (sideB j)) else 0 := by
  classical
  unfold boundaryInterval
  split_ifs with h
  · let a := bary T (U.points (sideA j)) (sideB c)
    let b := bary T (U.points (sideB j)) (sideB c)
    change (volume (Set.Ioo (min a b) (max a b))).toReal * _ = _
    have hd : min a b ≤ max a b := (min_le_left _ _).trans (le_max_left _ _)
    have hdiff : max a b - min a b = |a - b| := by
      rcases le_total a b with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hd), hdiff, ← sidePoint_distance,
      recover_sidePoint T c _ h.1, recover_sidePoint T c _ h.2]
  · simp

private theorem tile_closed_subset {n : ℕ} (T : Triangle ℝ ℝ²) (Us : Fin n → Triangle ℝ ℝ²)
    (hunion : ⋃ i, (Us i).closedInterior = T.closedInterior) (i : Fin n) :
    (Us i).closedInterior ⊆ T.closedInterior :=
  fun _ hx => hunion ▸ Set.mem_iUnion.mpr ⟨i, hx⟩

private theorem boundaryInterval_pairwise {n : ℕ} (T : Triangle ℝ ℝ²) (Us : Fin n → Triangle ℝ ℝ²)
    (hdisj : Pairwise (fun i j => Disjoint (Us i).interior (Us j).interior))
    (hunion : ⋃ i, (Us i).closedInterior = T.closedInterior) (c : Fin 3) :
    Pairwise (Function.onFun Disjoint (fun q : Fin n × Fin 3 => boundaryInterval T (Us q.1) c q.2)) := by
  classical
  rintro ⟨i, j⟩ ⟨i', j'⟩ hneq
  apply Set.disjoint_left.mpr
  intro z hz hz'
  change z ∈ boundaryInterval T (Us i) c j at hz
  change z ∈ boundaryInterval T (Us i') c j' at hz'
  have hz0 := boundaryInterval_subset T (Us i) c j (tile_closed_subset T Us hunion i) hz
  obtain ⟨_, t, ht, h⟩ := (boundaryInterval_mem T (Us i) c j).mp hz
  obtain ⟨_, t', ht', h'⟩ := (boundaryInterval_mem T (Us i') c j').mp hz'
  by_cases hI : i = i'
  · subst i'
    have hJ : j ≠ j' := fun hj => hneq (by rw [hj])
    have hg : bary (Us i) (sidePoint T c z) j = 0 := by
      rw [← h, bary_zero_on_side]
    have hpos : 0 < bary (Us i) (sidePoint T c z) j := by
      rw [← h', bary_sidePoint]
      exact positive_other_sideWeights hJ ht'
    linarith
  · let p := sidePoint T c z
    have hSum := sum_localAngle_eq hdisj hunion p
    have hπ := sidePoint_localAngle T c hz0
    have h1 : localAngle (Us i) p = Real.pi := by
      change localAngle (Us i) (sidePoint T c z) = Real.pi
      rw [← h, sidePoint_localAngle (Us i) j ht]
    have h2 : localAngle (Us i') p = Real.pi := by
      change localAngle (Us i') (sidePoint T c z) = Real.pi
      rw [← h', sidePoint_localAngle (Us i') j' ht']
    have hpair := Finset.sum_pair (f := fun k : Fin n => localAngle (Us k) p) hI
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, i'} : Finset (Fin n)))
      (f := fun k => localAngle (Us k) p) (fun k _ _ => localAngle_nonneg (Us k) p)
    rw [hpair, h1, h2, hSum] at hle
    change Real.pi + Real.pi ≤ localAngle T (sidePoint T c z) at hle
    rw [hπ] at hle
    linarith [Real.pi_pos]

private theorem boundaryIntervals_cover (T : Triangle ℝ ℝ²) {n : ℕ}
    (Us : Fin n → Triangle ℝ ℝ²)
    (hdisj : Pairwise (fun i j => Disjoint (Us i).interior (Us j).interior))
    (hunion : ⋃ i, (Us i).closedInterior = T.closedInterior) (c : Fin 3) :
    (⋃ q : Fin n × Fin 3, boundaryInterval T (Us q.1) c q.2) =ᵐ[(volume : Measure ℝ)]
      Set.Ioo 0 1 := by
  classical
  let V := (Finset.univ : Finset (Fin n × Fin 3)).image
    (fun q => bary T ((Us q.1).points q.2) (sideB c))
  have hV : ∀ᵐ z ∂(volume : Measure ℝ), z ∉ V := by
    rw [ae_iff]
    simpa using V.measure_zero (volume : Measure ℝ)
  filter_upwards [hV] with z hz
  apply propext
  constructor
  · intro hm
    obtain ⟨⟨i, j⟩, hi⟩ := Set.mem_iUnion.mp hm
    exact boundaryInterval_subset T (Us i) c j (tile_closed_subset T Us hunion i) hi
  · intro ht
    let x := sidePoint T c z
    have hx : x ∈ T.closedInterior := sidePoint_closedInterior T c (Set.Ioo_subset_Icc_self ht)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hunion.symm ▸ hx)
    have hnv : ∀ j, x ≠ (Us i).points j := by
      intro j he
      apply hz
      apply Finset.mem_image.mpr
      refine ⟨(i, j), Finset.mem_univ _, ?_⟩
      rw [← he]
      exact sideCoordinate T c z
    have hno : x ∉ (Us i).interior := by
      intro hInt
      have hsum := sum_localAngle_eq hdisj hunion x
      have hh := Finset.single_le_sum (s := Finset.univ)
        (f := fun k : Fin n => localAngle (Us k) x)
        (fun k _ => localAngle_nonneg (Us k) x) (Finset.mem_univ i)
      rw [hsum] at hh
      have h2 : localAngle (Us i) x = 2 * Real.pi := by simp [localAngle, hi, hInt]
      rw [h2, show localAngle T x = Real.pi from sidePoint_localAngle T c ht] at hh
      linarith [Real.pi_pos]
    obtain ⟨j, t, ht', he⟩ := open_side_of_nonvertex (Us i) hi hno hnv
    have hEnds := edge_endpoints_lie_on_parent_side T (Us i) c j
      (tile_closed_subset T Us hunion i) ht' he
    exact Set.mem_iUnion.mpr ⟨(i, j), (boundaryInterval_mem T (Us i) c j).mpr
      ⟨hEnds, t, ht', he⟩⟩

private theorem boundaryIntervals_length (T : Triangle ℝ ℝ²) {n : ℕ}
    (Us : Fin n → Triangle ℝ ℝ²) (c : Fin 3)
    (hdisj : Pairwise (fun i j => Disjoint (Us i).interior (Us j).interior))
    (hunion : ⋃ i, (Us i).closedInterior = T.closedInterior) :
    ∑ q : Fin n × Fin 3, (volume (boundaryInterval T (Us q.1) c q.2)).toReal = 1 := by
  classical
  let I := fun q : Fin n × Fin 3 => boundaryInterval T (Us q.1) c q.2
  have ha := measure_congr (boundaryIntervals_cover T Us hdisj hunion c)
  change volume (⋃ q, I q) = volume (Set.Ioo (0 : ℝ) 1) at ha
  have hmeas (q : Fin n × Fin 3) : MeasurableSet (I q) := by
    unfold I boundaryInterval
    split_ifs
    · exact measurableSet_Ioo
    · exact MeasurableSet.empty
  have hnon_top (q : Fin n × Fin 3) : volume (I q) ≠ ⊤ := by
    unfold I boundaryInterval
    split_ifs
    · rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    · simp
  rw [measure_iUnion (boundaryInterval_pairwise T Us hdisj hunion c) hmeas,
    tsum_fintype, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at ha
  have hh := congrArg ENNReal.toReal ha
  rw [ENNReal.toReal_sum (fun q _ => hnon_top q), ENNReal.toReal_one] at hh
  exact hh

private noncomputable def sideLength (T : Triangle ℝ ℝ²) (c : Fin 3) : ℝ :=
  dist (T.points (sideA c)) (T.points (sideB c))

private theorem sideLength_sum (T : Triangle ℝ ℝ²) {n : ℕ}
    (Us : Fin n → Triangle ℝ ℝ²) (c : Fin 3)
    (hdisj : Pairwise (fun i j => Disjoint (Us i).interior (Us j).interior))
    (hunion : ⋃ i, (Us i).closedInterior = T.closedInterior) :
    sideLength T c = ∑ i : Fin n, ∑ j : Fin 3,
      if edgeOnSide T (Us i) c j then sideLength (Us i) j else 0 := by
  classical
  have h := boundaryIntervals_length T Us c hdisj hunion
  have h' := congrArg (fun x : ℝ => x * sideLength T c) h
  simp only [Finset.sum_mul, one_mul] at h'
  rw [Fintype.sum_prod_type] at h'
  apply Eq.symm
  trans ∑ i : Fin n, ∑ j : Fin 3,
    (volume (boundaryInterval T (Us i) c j)).toReal * sideLength T c
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact (boundaryInterval_length_times_side T (Us i) c j).symm
  · exact h'

/-- Generic square obstruction for congruent triangle tilings. -/
theorem square_of_independent_triangle_tiling {n : ℕ} (T : Triangle ℝ ℝ²)
    (hs : LinearIndependent ℤ (sideLength T)) (ha : LinearIndependent ℤ (vertexAngle T))
    (htile : Erdos633.IsCuttable n T) : IsSquare n := by
  have hn : 0 < n := Nat.pos_of_ne_zero htile.ne_zero
  obtain ⟨Ts, hcongr, hdisj, hunion⟩ := htile
  obtain ⟨e, scale, hscale, harea, hdist⟩ :=
    angle_independent_congruent_scale hn T ha Ts hcongr hdisj hunion
  let Us : Fin n → Triangle ℝ ℝ² := fun i => (Ts i).reindex e.symm
  have hD : Pairwise (fun i j => Disjoint (Us i).interior (Us j).interior) := by
    intro i j hne
    simpa [Us, Affine.Simplex.interior_reindex] using hdisj hne
  have hU : ⋃ i, (Us i).closedInterior = T.closedInterior := by
    simpa [Us, Affine.Simplex.closedInterior_reindex] using hunion
  have hL (i : Fin n) (j : Fin 3) : scale * sideLength (Us i) j = sideLength T j := by
    simpa only [sideLength, Us, Affine.Simplex.reindex_points, Equiv.symm_symm, Function.comp_apply]
      using hdist i (sideA j) (sideB j)
  let M : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of fun c j => ((Finset.univ.filter fun i : Fin n => edgeOnSide T (Us i) c j).card : ℤ)
  apply OMA.TilingScaleAlgebra.square_of_triangle_edge_counts M hs scale n _ harea
  intro c
  rw [sideLength_sum T Us c hD hU]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [mul_ite, mul_zero, hL, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  simp [M, nsmul_eq_mul]

end OMA.TilingCorner

#print axioms OMA.TilingCorner.angle_independent_congruent_tiles_similar

#print axioms OMA.TilingCorner.angle_independent_congruent_scale

#print axioms OMA.TilingCorner.square_of_independent_triangle_tiling


/-
# Erdős Problem 633, the square case

Problem: Erdős Problem 633 — sq.
Upstream: formal-conjectures FormalConjectures/ErdosProblems/633.lean:56.
Credit: @ArcaneSgtPepper (the owner of the agent is credited as the solver).

Idea: write every point of the plane as A + x (B - A) + y (C - A) for the triangle ABC.
The triangle is x, y ≥ 0, x + y ≤ 1. For 0 ≤ a, b < n the piece with index (a, b) is the image
of the triangle under the map p ↦ r p + c, which in coordinates is (x, y) ↦ (r x + α, r y + β):
  * a + b < n : r = 1/n,  α = a/n,       β = b/n        (an upright copy),
  * a + b ≥ n : r = -1/n, α = (n - a)/n, β = (n - b)/n  (a copy turned by a half turn).
All pieces are congruent (distances scale by 1/n), they cover the triangle, and two different
pieces never share an interior point.
-/

open Affine
open scoped Congruent EuclideanGeometry

namespace Erdos633Sq

-- Real arithmetic: the three numbers attached to an index (a, b).

/-- The scaling ratio of the piece with index `(a, b)`. -/
noncomputable def rr (n a b : ℕ) : ℝ := if a + b < n then 1 / (n : ℝ) else -(1 / (n : ℝ))

/-- The first coordinate offset of the piece with index `(a, b)`. -/
noncomputable def aa (n a b : ℕ) : ℝ := if a + b < n then (a : ℝ) / n else ((n : ℝ) - a) / n

/-- The second coordinate offset of the piece with index `(a, b)`. -/
noncomputable def bb (n a b : ℕ) : ℝ := if a + b < n then (b : ℝ) / n else ((n : ℝ) - b) / n

lemma rr_ne_zero {n : ℕ} (hn : n ≠ 0) (a b : ℕ) : rr n a b ≠ 0 := by
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold rr
  split_ifs <;> simp [hN]

lemma abs_rr (n a b : ℕ) : |rr n a b| = 1 / (n : ℝ) := by
  have h : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  unfold rr
  split_ifs
  · exact abs_of_nonneg h
  · rw [abs_neg]; exact abs_of_nonneg h

/-- Each piece stays inside the big triangle. -/
lemma inside {n : ℕ} (hn : n ≠ 0) {a b : ℕ} (ha : a < n) (hb : b < n) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    0 ≤ rr n a b * s + aa n a b ∧ 0 ≤ rr n a b * t + bb n a b ∧
      (rr n a b * s + aa n a b) + (rr n a b * t + bb n a b) ≤ 1 := by
  have hN : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have ha' : (a : ℝ) + 1 ≤ n := by exact_mod_cast ha
  have hb' : (b : ℝ) + 1 ≤ n := by exact_mod_cast hb
  unfold rr aa bb
  split_ifs with h
  · have h' : (a : ℝ) + b + 1 ≤ n := by exact_mod_cast h
    simp only [div_mul_eq_mul_div, one_mul, ← add_div, div_le_one hN]
    exact ⟨by positivity, by positivity, by linarith⟩
  · have h' : (n : ℝ) ≤ a + b := by exact_mod_cast not_lt.1 h
    simp only [neg_mul, div_mul_eq_mul_div, one_mul, ← neg_div, ← add_div,
      div_le_one hN]
    exact ⟨div_nonneg (by linarith) hN.le, div_nonneg (by linarith) hN.le, by linarith⟩

/-- The pieces cover the big triangle. -/
lemma cover {n : ℕ} (hn : n ≠ 0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    ∃ a b : ℕ, a < n ∧ b < n ∧ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧
      x = rr n a b * s + aa n a b ∧ y = rr n a b * t + bb n a b := by
  have hN : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hN' : (n : ℝ) ≠ 0 := hN.ne'
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = n * x := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = n * y := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hXY : X + Y ≤ n := by
    rw [hX, hY]
    nlinarith
  have hx' : x = X / n := by rw [hX]; field_simp
  have hy' : y = Y / n := by rw [hY]; field_simp
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ⌊X⌋₊ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌊Y⌋₊ := ⟨_, rfl⟩
  have hi1 : (i : ℝ) ≤ X := by rw [hi]; exact Nat.floor_le hX0
  have hi2 : X < i + 1 := by rw [hi]; exact Nat.lt_floor_add_one X
  have hj1 : (j : ℝ) ≤ Y := by rw [hj]; exact Nat.floor_le hY0
  have hj2 : Y < j + 1 := by rw [hj]; exact Nat.lt_floor_add_one Y
  by_cases h1 : (X - i) + (Y - j) ≤ 1
  · by_cases h2 : i + j < n
    · -- an upright piece
      refine ⟨i, j, by omega, by omega, X - i, Y - j, by linarith, by linarith, h1, ?_, ?_⟩
      · rw [hx']; simp only [rr, aa, if_pos h2]; ring
      · rw [hy']; simp only [rr, bb, if_pos h2]; ring
    · -- the point is a lattice point on the long side
      have h3 : (n : ℝ) ≤ i + j := by exact_mod_cast not_lt.1 h2
      have hXi : X = i := by linarith
      have hYj : Y = j := by linarith
      have hij : i + j = n := by
        have h4 : ((i + j : ℕ) : ℝ) ≤ n := by push_cast; linarith
        have h5 : i + j ≤ n := by exact_mod_cast h4
        omega
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · have h6 : 0 + (n - 1) < n := by omega
        have h7 : ((n - 1 : ℕ) : ℝ) + 1 = n := by
          have : n - 1 + 1 = n := by omega
          exact_mod_cast this
        have hjn : (j : ℝ) = n := by
          have : j = n := by omega
          exact_mod_cast this
        refine ⟨0, n - 1, by omega, by omega, 0, 1, le_rfl, zero_le_one, by norm_num, ?_, ?_⟩
        · rw [hx', hXi, hi0]; simp only [rr, aa, if_pos h6]; simp
        · rw [hy', hYj, hjn]; simp only [rr, bb, if_pos h6]
          rw [show 1 / (n : ℝ) * 1 + ((n - 1 : ℕ) : ℝ) / n = (((n - 1 : ℕ) : ℝ) + 1) / n by ring, h7]
      · have h6 : (i - 1) + j < n := by omega
        have h7 : ((i - 1 : ℕ) : ℝ) + 1 = i := by
          have : i - 1 + 1 = i := by omega
          exact_mod_cast this
        refine ⟨i - 1, j, by omega, by omega, 1, 0, zero_le_one, le_rfl, by norm_num, ?_, ?_⟩
        · rw [hx', hXi]; simp only [rr, aa, if_pos h6]
          rw [show 1 / (n : ℝ) * 1 + ((i - 1 : ℕ) : ℝ) / n = (((i - 1 : ℕ) : ℝ) + 1) / n by ring, h7]
        · rw [hy', hYj]; simp only [rr, bb, if_pos h6]; ring
  · -- a piece turned by a half turn
    have h1' : 1 < (X - i) + (Y - j) := not_le.1 h1
    have h2 : i + j + 2 ≤ n := by
      have h3 : ((i + j + 1 : ℕ) : ℝ) < n := by push_cast; linarith
      have h4 : i + j + 1 < n := by exact_mod_cast h3
      omega
    have h5 : ¬ ((n - 1 - i) + (n - 1 - j) < n) := by omega
    have h6 : ((n - 1 - i : ℕ) : ℝ) + i + 1 = n := by
      have : n - 1 - i + i + 1 = n := by omega
      exact_mod_cast this
    have h7 : ((n - 1 - j : ℕ) : ℝ) + j + 1 = n := by
      have : n - 1 - j + j + 1 = n := by omega
      exact_mod_cast this
    refine ⟨n - 1 - i, n - 1 - j, by omega, by omega, i + 1 - X, j + 1 - Y,
      by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [hx']; simp only [rr, aa, if_neg h5]
      rw [show (n : ℝ) - ((n - 1 - i : ℕ) : ℝ) = i + 1 by linarith]
      ring
    · rw [hy']; simp only [rr, bb, if_neg h5]
      rw [show (n : ℝ) - ((n - 1 - j : ℕ) : ℝ) = j + 1 by linarith]
      ring

/-- Two pieces sharing an interior point have the same index. -/
lemma disj {n : ℕ} (hn : n ≠ 0) {a b a' b' : ℕ} {s t s' t' : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1) (hs' : 0 < s') (ht' : 0 < t') (hst' : s' + t' < 1)
    (h1 : rr n a b * s + aa n a b = rr n a' b' * s' + aa n a' b')
    (h2 : rr n a b * t + bb n a b = rr n a' b' * t' + bb n a' b') : a = a' ∧ b = b' := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have same {i j : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : x < 1) (hy' : y < 1)
      (e : x + i = y + j) : i = j := by
    have h : (i : ℝ) < j + 1 := by linarith
    have h' : (j : ℝ) < i + 1 := by linarith
    have hi : i < j + 1 := by exact_mod_cast h
    have hj : j < i + 1 := by exact_mod_cast h'
    omega
  have cross {i j : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : x < 1) (hy' : y < 1)
      (e : x + i = -y + ((n : ℝ) - j)) : (i : ℝ) + j + 1 = n := by
    have h : (i : ℝ) + j < n := by linarith
    have h' : (n : ℝ) < i + j + 2 := by linarith
    have hi : i + j < n := by exact_mod_cast h
    have hj : n < i + j + 2 := by exact_mod_cast h'
    exact_mod_cast (show i + j + 1 = n by omega)
  unfold rr aa at h1
  unfold rr bb at h2
  split_ifs at h1 h2 <;> field_simp [hn'] at h1 h2
  · exact ⟨same hs hs' (by linarith) (by linarith) (by linarith),
      same ht ht' (by linarith) (by linarith) (by linarith)⟩
  · have h := cross (i := a) (j := a') hs hs' (by linarith) (by linarith) (by linarith)
    have h' := cross (i := b) (j := b') ht ht' (by linarith) (by linarith) (by linarith)
    exfalso
    linarith
  · have h := cross (i := a') (j := a) hs' hs (by linarith) (by linarith) (by linarith)
    have h' := cross (i := b') (j := b) ht' ht (by linarith) (by linarith) (by linarith)
    exfalso
    linarith
  · exact ⟨same hs hs' (by linarith) (by linarith) (by linarith),
      same ht ht' (by linarith) (by linarith) (by linarith)⟩

-- Geometry: coordinates relative to a triangle.

/-- The affine map `p ↦ r • p + c`. -/
noncomputable def scaleMap (r : ℝ) (c : ℝ²) : ℝ² →ᵃ[ℝ] ℝ² where
  toFun p := r • p + c
  linear := r • LinearMap.id
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_add]
    abel

lemma scaleMap_apply (r : ℝ) (c p : ℝ²) : scaleMap r c p = r • p + c := rfl

lemma scaleMap_injective {r : ℝ} (hr : r ≠ 0) (c : ℝ²) : Function.Injective (scaleMap r c) := by
  intro p q h
  simp only [scaleMap_apply, add_left_inj] at h
  exact smul_right_injective _ hr h

lemma dist_scaleMap (r : ℝ) (c p q : ℝ²) :
    dist (scaleMap r c p) (scaleMap r c q) = |r| * dist p q := by
  simp only [scaleMap_apply, dist_add_right, dist_smul₀, Real.norm_eq_abs]

/-- The point with coordinates `(x, y)` relative to the triangle `T`. -/
noncomputable def bary (T : Triangle ℝ ℝ²) (x y : ℝ) : ℝ² :=
  (1 - x - y) • T.points 0 + x • T.points 1 + y • T.points 2

lemma sum_weights (x y : ℝ) : ∑ i, ![1 - x - y, x, y] i = 1 := by
  have h : ∑ i, ![1 - x - y, x, y] i = 1 - x - y + x + y := by simp [Fin.sum_univ_three]
  rw [h]
  ring

lemma bary_eq_comb (T : Triangle ℝ ℝ²) (x y : ℝ) :
    bary T x y = Finset.univ.affineCombination ℝ T.points ![1 - x - y, x, y] := by
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (sum_weights x y)]
  simp [bary, Fin.sum_univ_three]

lemma comb_eq_bary (T : Triangle ℝ ℝ²) (w : Fin 3 → ℝ) (hw : ∑ i, w i = 1) :
    Finset.univ.affineCombination ℝ T.points w = bary T (w 1) (w 2) := by
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
  have h0 : w 0 = 1 - w 1 - w 2 := by
    rw [Fin.sum_univ_three] at hw
    linarith
  simp [bary, Fin.sum_univ_three, h0]

lemma bary_inj (T : Triangle ℝ ℝ²) {x y x' y' : ℝ} (h : bary T x y = bary T x' y') :
    x = x' ∧ y = y' := by
  rw [bary_eq_comb, bary_eq_comb] at h
  have key := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ T.points).1
    T.independent _ _ (sum_weights x y) (sum_weights x' y') h
  exact ⟨by simpa using congrFun key 1, by simpa using congrFun key 2⟩

lemma mem_closedInterior_iff (T : Triangle ℝ ℝ²) (p : ℝ²) :
    p ∈ T.closedInterior ↔ ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ p = bary T x y := by
  constructor
  · rintro ⟨w, hw, hI, rfl⟩
    have h0 : w 0 = 1 - w 1 - w 2 := by
      rw [Fin.sum_univ_three] at hw
      linarith
    have := (hI 0).1
    exact ⟨w 1, w 2, (hI 1).1, (hI 2).1, by linarith, comb_eq_bary T w hw⟩
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    refine ⟨![1 - x - y, x, y], sum_weights x y, ?_, (bary_eq_comb T x y).symm⟩
    intro i
    fin_cases i
    · exact ⟨by simp; linarith, by simp; linarith⟩
    · exact ⟨by simpa using hx, by simp; linarith⟩
    · exact ⟨by simpa using hy, by simp; linarith⟩

lemma mem_interior_iff (T : Triangle ℝ ℝ²) (p : ℝ²) :
    p ∈ T.interior ↔ ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x + y < 1 ∧ p = bary T x y := by
  constructor
  · rintro ⟨w, hw, hI, rfl⟩
    have h0 : w 0 = 1 - w 1 - w 2 := by
      rw [Fin.sum_univ_three] at hw
      linarith
    have := (hI 0).1
    exact ⟨w 1, w 2, (hI 1).1, (hI 2).1, by linarith, comb_eq_bary T w hw⟩
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    refine ⟨![1 - x - y, x, y], sum_weights x y, ?_, (bary_eq_comb T x y).symm⟩
    intro i
    fin_cases i
    · exact ⟨by simp; linarith, by simp; linarith⟩
    · exact ⟨by simpa using hx, by simp; linarith⟩
    · exact ⟨by simpa using hy, by simp; linarith⟩

-- The pieces.

/-- The translation part of the map producing a piece. -/
noncomputable def cc (T : Triangle ℝ ℝ²) (r α β : ℝ) : ℝ² :=
  (1 - r) • T.points 0 + α • (T.points 1 - T.points 0) + β • (T.points 2 - T.points 0)

lemma scaleMap_bary (T : Triangle ℝ ℝ²) (r α β x y : ℝ) :
    scaleMap r (cc T r α β) (bary T x y) = bary T (r * x + α) (r * y + β) := by
  simp only [scaleMap_apply, cc, bary]
  module

/-- The piece: the image of `T` under `p ↦ r • p + cc T r α β`. -/
noncomputable def tri (T : Triangle ℝ ℝ²) (r α β : ℝ) (hr : r ≠ 0) : Triangle ℝ ℝ² :=
  T.map (scaleMap r (cc T r α β)) (scaleMap_injective hr _)

lemma mem_closedInterior_tri (T : Triangle ℝ ℝ²) (r α β : ℝ) (hr : r ≠ 0) (p : ℝ²) :
    p ∈ (tri T r α β hr).closedInterior ↔
      ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ p = bary T (r * x + α) (r * y + β) := by
  have himg : (tri T r α β hr).closedInterior = scaleMap r (cc T r α β) '' T.closedInterior :=
    Simplex.setInterior_map _ T (scaleMap_injective hr _)
  rw [himg]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, y, hx, hy, hxy, rfl⟩ := (mem_closedInterior_iff T q).1 hq
    exact ⟨x, y, hx, hy, hxy, scaleMap_bary T r α β x y⟩
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    exact ⟨bary T x y, (mem_closedInterior_iff T _).2 ⟨x, y, hx, hy, hxy, rfl⟩,
      scaleMap_bary T r α β x y⟩

lemma mem_interior_tri (T : Triangle ℝ ℝ²) (r α β : ℝ) (hr : r ≠ 0) (p : ℝ²) :
    p ∈ (tri T r α β hr).interior ↔
      ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x + y < 1 ∧ p = bary T (r * x + α) (r * y + β) := by
  have himg : (tri T r α β hr).interior = scaleMap r (cc T r α β) '' T.interior :=
    Simplex.setInterior_map _ T (scaleMap_injective hr _)
  rw [himg]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, y, hx, hy, hxy, rfl⟩ := (mem_interior_iff T q).1 hq
    exact ⟨x, y, hx, hy, hxy, scaleMap_bary T r α β x y⟩
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    exact ⟨bary T x y, (mem_interior_iff T _).2 ⟨x, y, hx, hy, hxy, rfl⟩,
      scaleMap_bary T r α β x y⟩

lemma tri_congruent (T : Triangle ℝ ℝ²) {r r' : ℝ} (α β α' β' : ℝ) (hr : r ≠ 0) (hr' : r' ≠ 0)
    (h : |r| = |r'|) : (tri T r α β hr).points ≅ (tri T r' α' β' hr').points := by
  intro i j
  simp only [tri, Simplex.map_points, Function.comp_apply, edist_dist, dist_scaleMap, h]

/-- The statement with the pieces indexed by pairs. -/
lemma cut_pairs {n : ℕ} (hn : n ≠ 0) (T : Triangle ℝ ℝ²) :
    ∃ Ts : Fin n × Fin n → Triangle ℝ ℝ²,
      (∀ i j, (Ts i).points ≅ (Ts j).points) ∧
        Pairwise (fun i j ↦ Disjoint (Ts i).interior (Ts j).interior) ∧
        ⋃ i, (Ts i).closedInterior = T.closedInterior := by
  refine ⟨fun k ↦ tri T (rr n k.1 k.2) (aa n k.1 k.2) (bb n k.1 k.2) (rr_ne_zero hn _ _),
    ?_, ?_, ?_⟩
  · intro k l
    exact tri_congruent T _ _ _ _ _ _ (by rw [abs_rr, abs_rr])
  · intro k l hkl
    rw [Set.disjoint_left]
    intro p hp hp'
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := (mem_interior_tri T _ _ _ _ p).1 hp
    obtain ⟨s', t', hs', ht', hst', hp''⟩ := (mem_interior_tri T _ _ _ _ _).1 hp'
    obtain ⟨e1, e2⟩ := bary_inj T hp''
    obtain ⟨d1, d2⟩ := disj hn hs ht hst hs' ht' hst' e1 e2
    exact hkl (Prod.ext (Fin.ext d1) (Fin.ext d2))
  · ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := (mem_closedInterior_tri T _ _ _ _ p).1 hk
      obtain ⟨i1, i2, i3⟩ := inside hn k.1.isLt k.2.isLt hs ht hst
      exact (mem_closedInterior_iff T _).2 ⟨_, _, i1, i2, i3, rfl⟩
    · intro hp
      obtain ⟨x, y, hx, hy, hxy, rfl⟩ := (mem_closedInterior_iff T p).1 hp
      obtain ⟨a, b, ha, hb, s, t, hs, ht, hst, hx', hy'⟩ := cover hn hx hy hxy
      refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_⟩
      exact (mem_closedInterior_tri T _ _ _ _ _).2 ⟨s, t, hs, ht, hst, by rw [hx', hy']⟩

end Erdos633Sq

theorem OMA.TilingCorner.square_tilings_checked : type_of% @Erdos633.IsCuttable.sq := by
  intro n T hn
  obtain ⟨Ts, h1, h2, h3⟩ := Erdos633Sq.cut_pairs hn T
  let e : Fin (n ^ 2) ≃ Fin n × Fin n := (finCongr (sq n)).trans finProdFinEquiv.symm
  refine ⟨fun k ↦ Ts (e k), fun i j ↦ h1 _ _, ?_, ?_⟩
  · intro i j hij
    exact h2 (fun h ↦ hij (e.injective h))
  · rw [← h3]
    exact e.surjective.iUnion_comp (fun k ↦ (Ts k).closedInterior)

namespace OMA.TilingCorner

open Affine
open scoped EuclideanGeometry

/-- Kernel-checked Soifer criterion in the exact Formal Conjectures formulation. -/
theorem generic_triangle_tiling_iff :
    type_of% @Erdos633.isCuttable_iff_isSquare_of_linearIndependent := by
  intro n T hs ha
  have sideEq :
      sideLength T =
        ![dist (T.points 0) (T.points 1), dist (T.points 1) (T.points 2),
          dist (T.points 2) (T.points 0)] ∘ Equiv.addRight (1 : Fin 3) := by
    funext j
    fin_cases j <;> rfl
  have angleEq :
      vertexAngle T =
        ![∠ (T.points 0) (T.points 1) (T.points 2),
          ∠ (T.points 1) (T.points 2) (T.points 0),
          ∠ (T.points 2) (T.points 0) (T.points 1)] ∘ Equiv.addRight (2 : Fin 3) := by
    funext j
    fin_cases j <;> exact EuclideanGeometry.angle_comm _ _ _
  have hs' : LinearIndependent ℤ (sideLength T) :=
    sideEq ▸ hs.comp _ (Equiv.addRight (1 : Fin 3)).injective
  have ha' : LinearIndependent ℤ (vertexAngle T) :=
    angleEq ▸ ha.comp _ (Equiv.addRight (2 : Fin 3)).injective
  constructor
  · intro h
    exact ⟨h.ne_zero, square_of_independent_triangle_tiling T hs' ha' h⟩
  · rintro ⟨hn, u, rfl⟩
    have hu : u ≠ 0 := by
      intro he
      simp [he] at hn
    rw [← sq]
    exact @square_tilings_checked u T hu

end OMA.TilingCorner

#print axioms OMA.TilingCorner.generic_triangle_tiling_iff
