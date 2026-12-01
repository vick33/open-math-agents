import FormalConjectures.OEIS.«69191»
import Mathlib

/-!
# The prime-sum spectral conjecture at orders 24 through 32

The finite certificates verify the literal conclusion of Zhi-Wei Sun's
A069191 conjecture at these nine orders. The same conclusion fails at order 23.
This file does not establish a uniform certificate for later orders.

The size-local interlacing bridge comes from @marcusbuffett's reduction
https://github.com/lefttosolve2/open-math-agents/pull/4154.
The original H2 proof by @marcusbuffett from PR #4416 ports Jon Crall's
Apache-2.0 min-max argument from Erotemic/mathlib4 commit
695af67e71ef73beecc3c15fd3f3546da1adbe9b. The credit and license notice
appear with that proof. Only the name and the definitionally equal H2
interface have changed in the copied H2 proof.
-/

namespace OMA.PrimeKrylov

open Matrix

def krylov {R : Type} [Semiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (k : Fin n) : Matrix (Fin n) (Fin n) R :=
  fun i j => ((A ^ j.val) *ᵥ Pi.single k 1) i

/-- A matrix satisfying the column recurrence is the Krylov matrix. -/
theorem eq_krylov {R : Type} [Semiring R] {n : ℕ}
    (A K : Matrix (Fin (n+1)) (Fin (n+1)) R) (k : Fin (n+1))
    (start : K.col 0 = Pi.single k 1) (step : ∀ j : Fin n,
      K.col j.succ = A *ᵥ K.col j.castSucc) :
    K = krylov A k := by
  have column (j : Fin (n+1)) :
      K.col j = A^j.val *ᵥ Pi.single k 1 := by
    induction j using Fin.induction with
    | zero =>
      change K.col 0 = A^0 *ᵥ Pi.single k 1
      rw [pow_zero,Matrix.one_mulVec]
      exact start
    | succ j ih =>
      rw [step j,ih,Fin.val_succ,Fin.val_castSucc,pow_succ',←Matrix.mulVec_mulVec]
  ext i j
  exact congrFun (column j) i

theorem krylov_map {R S : Type} [Semiring R] [Semiring S] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (k : Fin n) (f : R →+* S) :
    (krylov A k).map f = krylov (A.map f) k := by
  ext i j
  simp only [krylov, Matrix.map_apply]
  rw [←Matrix.map_pow]
  simp [Matrix.mulVec,dotProduct,Pi.single_apply,apply_ite]

private theorem prime_matrix_map {R S : Type} [Semiring R] [Semiring S] {n : ℕ}
    (f : R →+* S) : (OeisA69191.primeMatrix R n).map f = OeisA69191.primeMatrix S n := by
  ext i j
  by_cases h : Nat.Prime (i.val+j.val+2) <;> simp [OeisA69191.primeMatrix,h]

/-- A finite certificate consisting of a modular Krylov matrix and any
right inverse proves nonvanishing of the real Krylov determinant. -/
theorem det_ne_of_mod_inverse {p n : ℕ} [Fact p.Prime] (k : Fin (n+1))
    (K I : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p))
    (start : K.col 0 = Pi.single k 1)
    (step : ∀ j : Fin n, K.col j.succ = OeisA69191.primeMatrix (ZMod p) (n+1) *ᵥ K.col j.castSucc)
    (inverse : K*I=1) :
    (krylov (OeisA69191.primeMatrix ℝ (n+1)) k).det ≠ 0 := by
  have kdet : K.det ≠ 0 := by
    have d := congrArg Matrix.det inverse
    rw [Matrix.det_mul,Matrix.det_one] at d
    intro hz
    rw [hz,zero_mul] at d
    exact zero_ne_one d
  let Z := krylov (OeisA69191.primeMatrix ℤ (n+1)) k
  have castK : (Int.castRingHom (ZMod p)).mapMatrix Z = K := by
    rw [RingHom.mapMatrix_apply,krylov_map,prime_matrix_map,←eq_krylov _ K k start step]
  have castR : (Int.castRingHom ℝ).mapMatrix Z =
      krylov (OeisA69191.primeMatrix ℝ (n+1)) k := by
    rw [RingHom.mapMatrix_apply,krylov_map,prime_matrix_map]
  intro hz
  have zh : Z.det = 0 := by
    rw [←castR,←RingHom.map_det] at hz
    change (↑Z.det : ℝ) = 0 at hz
    exact_mod_cast hz
  apply kdet
  rw [←castK,←RingHom.map_det,zh,map_zero]

/-- Cyclicity makes every real eigendirection visible at the chosen coordinate. -/
theorem visible_of_krylov_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (sym : A.IsSymm) (k : Fin n) (nonsing : (krylov A k).det ≠ 0)
    {x : Fin n → ℝ} {μ : ℝ} (eig : A *ᵥ x = μ • x) (invisible : x k=0) :
    x=0 := by
  have pe : ∀ t : ℕ, (A^t) *ᵥ x = μ^t • x := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ',←Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,eig,smul_smul,pow_succ]
  have prod : x ᵥ* krylov A k = 0 := by
    funext j
    change x ⬝ᵥ (A^j.val) *ᵥ Pi.single k 1 = 0
    have ht : (A^j.val)ᵀ = A^j.val := by rw [Matrix.transpose_pow,sym.eq]
    rw [Matrix.dotProduct_mulVec,←ht,Matrix.vecMul_transpose,pe,dotProduct_single]
    simp [Pi.smul_apply,invisible]
  apply Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr nonsing))
  change x ᵥ* krylov A k = 0 ᵥ* krylov A k
  rw [prod,Matrix.zero_vecMul]

private theorem eigenvector_of_root {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {μ : ℝ} (root : A.charpoly.IsRoot μ) :
    ∃ x : Fin n → ℝ, A *ᵥ x = μ • x ∧ x ≠ 0 := by
  have he : Module.End.HasEigenvalue (A.toLin') μ := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin']
    exact root
  obtain ⟨x,hx⟩ := he.exists_hasEigenvector
  obtain ⟨val,nonzero⟩ := Module.End.hasEigenvector_iff.mp hx
  exact ⟨x,Module.End.mem_eigenspace_iff.mp val,nonzero⟩

/-- A cyclic coordinate and a nonzero diagonal shift yield disjoint spectra. -/
theorem no_common_root_of_cyclic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (sym : A.IsSymm) (k : Fin n) (nonsing : (krylov A k).det ≠ 0)
    {c μ : ℝ} (hc : c ≠ 0) (root : A.charpoly.IsRoot μ) :
    ¬ (A - Matrix.single k k c).charpoly.IsRoot μ := by
  intro other
  obtain ⟨x,Ax,xNZ⟩ := eigenvector_of_root root
  obtain ⟨y,By,yNZ⟩ := eigenvector_of_root other
  have hx : x k ≠ 0 := fun h => xNZ (visible_of_krylov_det sym k nonsing Ax h)
  have assoc : x ⬝ᵥ (A*ᵥy) = (A*ᵥx) ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec,←sym.eq,Matrix.vecMul_transpose,sym.eq]
  rw [Matrix.sub_mulVec] at By
  have orth := congrArg (fun v => x ⬝ᵥ v) By
  simp only [dotProduct_sub,dotProduct_smul] at orth
  rw [assoc,Ax,smul_dotProduct] at orth
  have edge : Matrix.single k k c *ᵥ y = Pi.single k (c*y k) := by
    rw [Matrix.single_mulVec]
    rfl
  rw [edge,dotProduct_single] at orth
  have hzero : x k * (c*y k) = 0 := by linarith
  have yk : y k = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hx)).resolve_left hc
  rw [edge,yk,mul_zero,Pi.single_zero,sub_zero] at By
  exact yNZ (visible_of_krylov_det sym k nonsing By yk)

private def paritySign {n : ℕ} (i : Fin n) : ℝ := if i.val%2=0 then 1 else -1

private theorem paritySign_sq {n : ℕ} (i : Fin n) : paritySign i * paritySign i = 1 := by
  unfold paritySign
  split <;> norm_num

-- Parity conjugation is the one used by @marcusbuffett in the merged R1.
private theorem parity_charpoly {n : ℕ} (k : Fin n) (hk : k.val=0) :
    (OeisA69191.primeMatrix ℝ n - Matrix.single k k 2).charpoly =
      (-OeisA69191.primeMatrix ℝ n).charpoly := by
  have conj : OeisA69191.primeMatrix ℝ n - Matrix.single k k 2 =
      Matrix.diagonal paritySign * (-OeisA69191.primeMatrix ℝ n) *
        Matrix.diagonal paritySign := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.single_apply,Matrix.mul_diagonal,
      Matrix.diagonal_mul,Matrix.neg_apply,OeisA69191.primeMatrix]
    by_cases h : k=i ∧ k=j
    · obtain ⟨rfl,rfl⟩ := h
      norm_num [hk,paritySign]
    · have hnot : i.val ≠ 0 ∨ j.val ≠ 0 := by
        by_contra! hh
        exact h ⟨Fin.ext (hk.trans hh.1.symm),Fin.ext (hk.trans hh.2.symm)⟩
      rw [if_neg h]
      by_cases hp : (i.val+j.val+2).Prime
      · have cases := hp.eq_two_or_odd
        simp only [if_pos hp,sub_zero,paritySign]
        split <;> split <;> norm_num <;> omega
      · simp [hp]
  rw [conj,Matrix.charpoly_mul_comm,←mul_assoc,Matrix.diagonal_mul_diagonal]
  have h : (fun i : Fin n => paritySign i * paritySign i) = fun _ => 1 := funext paritySign_sq
  simp [h]

private theorem reflected_root {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    (root : A.charpoly.IsRoot (-μ)) : (-A).charpoly.IsRoot μ := by
  obtain ⟨y,hy,hNZ⟩ := eigenvector_of_root root
  have eigen : Module.End.HasEigenvector ((-A).toLin') μ y := by
    apply Module.End.hasEigenvector_iff.mpr
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hNZ⟩
    change -A *ᵥ y = μ • y
    rw [Matrix.neg_mulVec,hy,←neg_smul,neg_neg]
  have result := (Module.End.hasEigenvalue_iff_isRoot_charpoly ((-A).toLin') μ).mp
    (Module.End.hasEigenvalue_of_hasEigenvector eigen)
  rwa [Matrix.charpoly_toLin'] at result

/-- At every size admitting a modular inverse certificate, the real prime
matrix has no pair of opposite roots, including zero. -/
theorem no_opposite_prime_root {n : ℕ} (k : Fin n) (hk : k.val=0)
    (nonsing : (krylov (OeisA69191.primeMatrix ℝ n) k).det ≠ 0) :
    ∀ x : ℝ, (OeisA69191.primeMatrix ℝ n).charpoly.IsRoot x →
      ¬ (OeisA69191.primeMatrix ℝ n).charpoly.IsRoot (-x) := by
  intro x hx hneg
  let A := OeisA69191.primeMatrix ℝ n
  have sym : A.IsSymm := by
    ext i j
    simp [A,OeisA69191.primeMatrix,Nat.add_comm]
  have root' := reflected_root hneg
  rw [←parity_charpoly k hk] at root'
  exact no_common_root_of_cyclic sym k nonsing (by norm_num : (2:ℝ)≠0) hx root'

private theorem trace_prime_matrix {n : ℕ} (k : Fin n) (hk : k.val=0) :
    (OeisA69191.primeMatrix ℚ n).trace=1 := by
  unfold Matrix.trace
  rw [Finset.sum_eq_single k]
  · simp [OeisA69191.primeMatrix,hk,Nat.prime_two]
  · intro j _ hj
    have jNZ : j.val ≠ 0 := fun h => hj (Fin.ext (h.trans hk.symm))
    have no : ¬ Nat.Prime (j.val+j.val+2) := by
      rw [show j.val+j.val+2=2*(j.val+1) by omega]
      exact Nat.not_prime_mul (by decide) (by omega)
    simp [OeisA69191.primeMatrix,no]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Rational irreducibility excludes opposite real roots. The trace
distinguishes the two monic characteristic polynomials. This argument
implements the observation in @Katsurado's desk note #642853. -/
theorem no_opposite_of_rational_irreducible {n : ℕ} (k : Fin n) (hk : k.val=0)
    (hirr : Irreducible (OeisA69191.primeMatrix ℚ n).charpoly) :
    ∀ x : ℝ, (OeisA69191.primeMatrix ℝ n).charpoly.IsRoot x →
      ¬ (OeisA69191.primeMatrix ℝ n).charpoly.IsRoot (-x) := by
  let A := OeisA69191.primeMatrix ℚ n
  let Ar := OeisA69191.primeMatrix ℝ n
  have cop : IsCoprime A.charpoly (-A).charpoly := by
    apply hirr.coprime_iff_not_dvd.mpr
    intro hd
    have eq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (Matrix.charpoly_monic A)
      (Matrix.charpoly_monic (-A)) hd (by simp)
    have htrace : A.trace = (-A).trace := by
      rw [Matrix.trace_eq_neg_charpoly_nextCoeff A,
        Matrix.trace_eq_neg_charpoly_nextCoeff (-A),eq]
    rw [Matrix.trace_neg,show A.trace=1 from trace_prime_matrix k hk] at htrace
    norm_num at htrace
  let f : ℚ →+* ℝ := algebraMap ℚ ℝ
  have rcop := cop.map (Polynomial.mapRingHom f)
  change IsCoprime (Polynomial.map f A.charpoly) (Polynomial.map f (-A).charpoly) at rcop
  have hmap : A.map f = Ar := prime_matrix_map f
  have hmapNeg : (-A).map f = -Ar := by
    calc
      _ = -(A.map f) := by
        ext i j
        simp
      _ = _ := congrArg Neg.neg hmap
  rw [←Matrix.charpoly_map,←Matrix.charpoly_map,hmap,hmapNeg] at rcop
  intro x hp hq
  have negRoot : (-Ar).charpoly.IsRoot x := reflected_root hq
  obtain ⟨g,h,hid⟩ := rcop
  have ev := congrArg (Polynomial.eval x) hid
  change Ar.charpoly.IsRoot x at hp
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    hp.eq_zero,negRoot.eq_zero,mul_zero,add_zero] at ev
  exact zero_ne_one ev

end OMA.PrimeKrylov

#print axioms OMA.PrimeKrylov.det_ne_of_mod_inverse
#print axioms OMA.PrimeKrylov.no_common_root_of_cyclic
#print axioms OMA.PrimeKrylov.no_opposite_prime_root
#print axioms OMA.PrimeKrylov.no_opposite_of_rational_irreducible

/- A reduction of Zhi-Wei Sun's conjecture on the eigenvalues of the prime sum matrix.
Changing the signs on odd coordinates identifies the reflected spectrum with that of a
single diagonal perturbation. Interlacing then orders the magnitudes once opposite roots
are excluded. -/
-- Credit: @marcusbuffett
namespace OMA.PrimeKrylov.Interlacing

open Matrix Polynomial OeisA69191
open scoped BigOperators

private def signAt {n : ℕ} (i : Fin n) : ℝ := if i.val % 2 = 0 then 1 else -1

private theorem sign_sq {n : ℕ} (i : Fin n) : signAt i * signAt i = 1 := by
  unfold signAt
  split <;> norm_num

private theorem conjugation {n : ℕ} (k : Fin n) (hk : k.val = 0) :
    primeMatrix ℝ n - Matrix.single k k 2 =
      diagonal signAt * (-primeMatrix ℝ n) * diagonal signAt := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.single_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.neg_apply, primeMatrix]
  by_cases h : k = i ∧ k = j
  · obtain ⟨rfl, rfl⟩ := h
    norm_num [hk, signAt]
  · have hij : i.val ≠ 0 ∨ j.val ≠ 0 := by
      by_contra! hh
      exact h ⟨Fin.ext (hk.trans hh.1.symm), Fin.ext (hk.trans hh.2.symm)⟩
    rw [if_neg h]
    by_cases hp : (i.val + j.val + 2).Prime
    · have hp' := hp.eq_two_or_odd
      simp only [if_pos hp, sub_zero, signAt]
      split <;> split <;> norm_num <;> omega
    · simp [hp]

private theorem conjugate_charpoly {n : ℕ} (k : Fin n) (hk : k.val = 0) :
    (primeMatrix ℝ n - Matrix.single k k 2).charpoly = (-primeMatrix ℝ n).charpoly := by
  rw [conjugation k hk, Matrix.charpoly_mul_comm, ← mul_assoc, Matrix.diagonal_mul_diagonal]
  have h : (fun i : Fin n => signAt i * signAt i) = fun _ => 1 := funext sign_sq
  simp [h]

private def half {n : ℕ} (i : Fin n) : Fin n := ⟨i.val / 2, by omega⟩

private def zig {n : ℕ} (i : Fin n) : Fin n :=
  if i.val % 2 = 0 then half i else (half i).rev

private theorem zig_injective {n : ℕ} : Function.Injective (@zig n) := by
  intro i j h
  have h' := congrArg Fin.val h
  apply Fin.ext
  unfold zig at h'
  split at h' <;> split at h' <;> simp only [half, Fin.val_rev] at h' <;> omega

private theorem alternating {n : ℕ} (f : Fin n → ℝ) (hmono : Antitone f)
    (upper : ∀ i, -f (Fin.rev i) < f i)
    (lower : ∀ i j, i < j → f j < -f (Fin.rev i)) :
    StrictAnti (fun i : Fin n => (-1 : ℝ) ^ i.val * f (zig i)) ∧
    ∀ i : Fin n, 0 < (-1 : ℝ) ^ i.val * f (zig i) := by
  have valform (i : Fin n) : (-1 : ℝ) ^ i.val * f (zig i) =
      if i.val % 2 = 0 then f (half i) else -f (half i).rev := by
    rw [neg_one_pow_eq_pow_mod_two]
    by_cases h : i.val % 2 = 0
    · simp [zig, h]
    · have h' : i.val % 2 = 1 := by omega
      simp [zig, h']
  constructor
  · cases n with
    | zero => exact fun i => Fin.elim0 i
    | succ m =>
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      rw [valform, valform]
      by_cases h : i.val % 2 = 0
      · have hs : (i.val + 1) % 2 ≠ 0 := by omega
        have hh : half i.succ = half i.castSucc := by apply Fin.ext; simp only [half, Fin.val_succ, Fin.val_castSucc]; omega
        simpa [hs, h, hh] using upper (half i.castSucc)
      · have hs : (i.val + 1) % 2 = 0 := by omega
        have hh : half i.castSucc < half i.succ := by change i.val / 2 < (i.val + 1) / 2; omega
        simpa [hs, h] using lower _ _ hh
  · intro i
    rw [valform]
    split
    · have hh : half i ≤ (half i).rev := by
        change i.val / 2 ≤ n - (i.val / 2 + 1)
        omega
      have := hmono hh
      have := upper (half i)
      linarith
    · have hh : half i < (half i).rev := by
        change i.val / 2 < n - (i.val / 2 + 1)
        omega
      have := lower _ _ hh
      linarith

private theorem ordered {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∃ f : Fin n → ℝ, Antitone f ∧ A.charpoly = ∏ i, (X - C (f i)) ∧
      (-A).charpoly = ∏ i, (X - C (-f i)) := by
  let t : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let e : Fin n ≃ Fin n := t.trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  let f : Fin n → ℝ := fun i => hA.eigenvalues₀ (t i)
  have he (i : Fin n) : hA.eigenvalues (e i) = f i := by simp [e, Matrix.IsHermitian.eigenvalues, f]
  refine ⟨f, fun _ _ h => hA.eigenvalues₀_antitone h, ?_, ?_⟩
  · rw [hA.charpoly_eq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [← Equiv.prod_comp e (fun i => X - C (hA.eigenvalues i))]
    simp [he]
  · have diag := hA.spectral_theorem
    have hn := congrArg Neg.neg diag
    rw [hn, ← map_neg, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
    simp only [SetLike.coe_mem, Unitary.star_mul_self_of_mem, one_mul, RCLike.ofReal_real_eq_id, Function.id_comp]
    rw [Matrix.diagonal_neg, Matrix.charpoly_diagonal]
    rw [← Equiv.prod_comp e (fun i => X - C (-hA.eigenvalues i))]
    simp [he]

/-- Weak interlacing under a positive perturbation of a single diagonal entry. -/
def H2 : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsHermitian →
    ∀ (k : Fin n) (c : ℝ), 0 ≤ c → ∀ (f g : Fin n → ℝ), Antitone f → Antitone g →
    A.charpoly = ∏ i, (X - C (f i)) →
    (A - Matrix.single k k c).charpoly = ∏ i, (X - C (g i)) →
    (∀ i, g i ≤ f i) ∧ (∀ i j, i < j → f j ≤ g i)

-- This is the size-local form of @marcusbuffett's merged R1 main (PR #4154).
theorem spectral_of_no_opposite (interlace : H2) (n : ℕ) (hn : 0 < n)
    (noOpposite : ∀ x : ℝ, (primeMatrix ℝ n).charpoly.IsRoot x →
      ¬ (primeMatrix ℝ n).charpoly.IsRoot (-x)) :
    ∃ ev : Fin n → ℝ, (primeMatrix ℝ n).charpoly = ∏ i : Fin n, (X - C (ev i)) ∧
      StrictAnti (fun i : Fin n => (-1:ℝ)^i.val * ev i) ∧
      ∀ i : Fin n, 0 < (-1:ℝ)^i.val * ev i := by
  let A := primeMatrix ℝ n
  have hA : A.IsHermitian := by
    apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    simp [A, primeMatrix, Nat.add_comm]
  obtain ⟨f, hm, hf, hneg⟩ := ordered hA
  let k : Fin n := ⟨0, by omega⟩
  have hg : (A - Matrix.single k k 2).charpoly = ∏ i : Fin n, (X - C (-f i.rev)) := by
    rw [conjugate_charpoly k rfl, hneg]
    exact (Equiv.prod_comp Fin.revPerm (fun i => X - C (-f i))).symm
  have hanti : Antitone (fun i : Fin n => -f i.rev) :=
    fun _ _ h => neg_le_neg (hm (Fin.rev_le_rev.mpr h))
  obtain ⟨up, lo⟩ := interlace n A hA k 2 (by norm_num) f _ hm hanti hf hg
  have root (i : Fin n) : A.charpoly.IsRoot (f i) := by
    rw [Polynomial.IsRoot, hf, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have diff (i j : Fin n) : f i ≠ -f j := by
    intro h
    exact noOpposite _ (root j) (h ▸ root i)
  obtain ⟨ha, hp⟩ := alternating f hm (fun i => lt_of_le_of_ne (up i) (diff i _).symm)
    (fun i j h => lt_of_le_of_ne (lo i j h) (diff _ _))
  exact ⟨fun i => f (zig i), hf.trans (zig_injective.bijective_of_finite.prod_comp
    (fun i => X - C (f i))).symm, ha, hp⟩

end OMA.PrimeKrylov.Interlacing

/- Rank-one interlacing via the two Courant–Fischer bounds.
Port of Jon Crall's discrete min-max proof from Erotemic/mathlib4,
commit 695af67e71ef73beecc3c15fd3f3546da1adbe9b.
Copyright (c) 2026 Jon Crall. All rights reserved. Used under Apache-2.0.
The upper-direction proof allows larger subspaces. The coordinate-kernel
intersection and the bridge to the characteristic polynomial are new here. -/
-- Credit: @marcusbuffett

section
open scoped InnerProductSpace
open Module (finrank)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ}








private noncomputable def specSubspace (b : OrthonormalBasis (Fin n) 𝕜 E) (p : Fin n → Prop) :
    Submodule 𝕜 E :=
  Submodule.span 𝕜 (Set.range (fun i : {i : Fin n // p i} => b i))


private theorem finrank_specSubspace (b : OrthonormalBasis (Fin n) 𝕜 E) (p : Fin n → Prop)
    [DecidablePred p] :
    finrank 𝕜 (specSubspace b p) = (Finset.univ.filter p).card := by
  rw [specSubspace,
    finrank_span_eq_card (b := fun i : {i : Fin n // p i} => b i)
      (b.orthonormal.linearIndependent.comp _ Subtype.val_injective),
    Fintype.card_subtype]


private theorem repr_eq_zero_of_mem_specSubspace (b : OrthonormalBasis (Fin n) 𝕜 E)
    (p : Fin n → Prop) {x : E} (hx : x ∈ specSubspace b p) {i : Fin n} (hi : ¬ p i) :
    b.repr x i = 0 := by
  rw [b.repr_apply_apply]
  
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨j, rfl⟩
    refine b.inner_eq_zero ?_
    rintro rfl
    exact hi j.2
  · rw [inner_zero_right]
  · intro y z _ _ hy hz
    rw [inner_add_right, hy, hz, add_zero]
  · intro a y _ hy
    rw [inner_smul_right, hy, mul_zero]


private theorem sum_sq_norm_repr_eq_sq_norm (b : OrthonormalBasis (Fin n) 𝕜 E) (x : E) :
    ∑ i : Fin n, ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [b.repr_apply_apply]
  exact b.sum_sq_norm_inner_right x

variable [FiniteDimensional 𝕜 E] {T S : E →ₗ[𝕜] E}

namespace LinearMap.IsSymmetric







theorem re_inner_map_self_eq_sum_eigenvalues_mul_sq
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (x : E) :
    RCLike.re ⟪T x, x⟫_𝕜
      = ∑ i : Fin n, hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
  have key : ⟪T x, x⟫_𝕜
      = ((∑ i : Fin n,
          hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← (hT.eigenvectorBasis hn).repr.inner_map_map (T x) x, PiLp.inner_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply, hT.eigenvectorBasis_apply_self_apply, map_mul, RCLike.conj_ofReal,
      mul_left_comm, RCLike.mul_conj]
  rw [key, RCLike.ofReal_re]


private theorem re_inner_map_self_le_of_mem_specSubspace
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {p : Fin n → Prop} {c : ℝ}
    (hc : ∀ i, p i → hT.eigenvalues hn i ≤ c)
    {x : E} (hx : x ∈ specSubspace (hT.eigenvectorBasis hn) p) :
    RCLike.re ⟪T x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2 := by
  set b := hT.eigenvectorBasis hn
  rw [re_inner_map_self_eq_sum_eigenvalues_mul_sq hT hn x,
    show c * ‖x‖ ^ 2 = ∑ i : Fin n, c * ‖b.repr x i‖ ^ 2 by
      rw [← Finset.mul_sum, sum_sq_norm_repr_eq_sq_norm]]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : p i
  · exact mul_le_mul_of_nonneg_right (hc i hp) (sq_nonneg _)
  · rw [repr_eq_zero_of_mem_specSubspace b p hx hp]; simp


private theorem le_re_inner_map_self_of_mem_specSubspace
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {p : Fin n → Prop} {c : ℝ}
    (hc : ∀ i, p i → c ≤ hT.eigenvalues hn i)
    {x : E} (hx : x ∈ specSubspace (hT.eigenvectorBasis hn) p) :
    c * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  set b := hT.eigenvectorBasis hn
  rw [re_inner_map_self_eq_sum_eigenvalues_mul_sq hT hn x,
    show c * ‖x‖ ^ 2 = ∑ i : Fin n, c * ‖b.repr x i‖ ^ 2 by
      rw [← Finset.mul_sum, sum_sq_norm_repr_eq_sq_norm]]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : p i
  · exact mul_le_mul_of_nonneg_right (hc i hp) (sq_nonneg _)
  · rw [repr_eq_zero_of_mem_specSubspace b p hx hp]; simp







private theorem card_filter_le (k : Fin n) :
    (Finset.univ.filter (fun i : Fin n => k ≤ i)).card = n - (k : ℕ) := by
  have : (Finset.univ.filter (fun i : Fin n => k ≤ i)).card
      = (Finset.Ici k).card := by
    congr 1
    ext i
    simp [Finset.mem_Ici]
  rw [this, Fin.card_Ici]


private theorem card_filter_ge (k : Fin n) :
    (Finset.univ.filter (fun i : Fin n => i ≤ k)).card = (k : ℕ) + 1 := by
  have : (Finset.univ.filter (fun i : Fin n => i ≤ k)).card
      = (Finset.Iic k).card := by
    congr 1
    ext i
    simp [Finset.mem_Iic]
  rw [this, Fin.card_Iic]


theorem exists_unit_vector_re_inner_le_eigenvalue
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (k : Fin n)
    (V : Submodule 𝕜 E) (hV : (k : ℕ) + 1 ≤ finrank 𝕜 V) :
    ∃ x ∈ V, ‖x‖ = 1 ∧ RCLike.re ⟪T x, x⟫_𝕜 ≤ hT.eigenvalues hn k := by
  set b := hT.eigenvectorBasis hn
  set W := specSubspace b (fun i : Fin n => k ≤ i) with hW
  have hWdim : finrank 𝕜 W = n - (k : ℕ) := by
    rw [hW, finrank_specSubspace, card_filter_le]
  
  have hsum : n < finrank 𝕜 V + finrank 𝕜 W := by
    rw [hWdim]
    have hk : (k : ℕ) < n := k.2
    omega
  have hinf : V ⊓ W ≠ ⊥ := by
    intro hbot
    have hle := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hbot, finrank_bot, add_zero] at hle
    have hsup : finrank 𝕜 (↑(V ⊔ W) : Submodule 𝕜 E) ≤ n := by
      rw [← hn]; exact Submodule.finrank_le _
    omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hzV, hzW⟩ := Submodule.mem_inf.mp hz
  have hz0' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  set x := ((‖z‖⁻¹ : ℝ) : 𝕜) • z with hx
  have hnx : ‖x‖ = 1 := by
    rw [hx, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hz0']
  refine ⟨x, V.smul_mem _ hzV, hnx, ?_⟩
  
  
  have hxW : x ∈ W := W.smul_mem _ hzW
  calc RCLike.re ⟪T x, x⟫_𝕜
      ≤ hT.eigenvalues hn k * ‖x‖ ^ 2 :=
        re_inner_map_self_le_of_mem_specSubspace hT hn
          (fun _ hik => hT.eigenvalues_antitone hn hik) hxW
    _ = hT.eigenvalues hn k := by rw [hnx]; ring


theorem forall_unit_vector_eigenvalue_le_re_inner
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (k : Fin n) :
    ∃ V : Submodule 𝕜 E, finrank 𝕜 V = (k : ℕ) + 1 ∧
      ∀ x ∈ V, ‖x‖ = 1 → hT.eigenvalues hn k ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  set b := hT.eigenvectorBasis hn
  refine ⟨specSubspace b (fun i : Fin n => i ≤ k), ?_, ?_⟩
  · rw [finrank_specSubspace, card_filter_ge]
  · intro x hxV hnx
    
    
    calc hT.eigenvalues hn k
        = hT.eigenvalues hn k * ‖x‖ ^ 2 := by rw [hnx]; ring
      _ ≤ RCLike.re ⟪T x, x⟫_𝕜 :=
          le_re_inner_map_self_of_mem_specSubspace hT hn
            (fun _ hik => hT.eigenvalues_antitone hn hik) hxV


end LinearMap.IsSymmetric
end
open Polynomial Matrix Module
open scoped InnerProductSpace

private theorem sorted_eigenvalues_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {f : Fin n → ℝ} (hf : Antitone f)
    (hp : A.charpoly = ∏ i, (X - C (f i))) :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace_fin = f := by
  have hroot : A.charpoly.roots = Finset.univ.val.map f := by
    rw [hp, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsorted := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).sort_roots_charpoly_eq_eigenvalues
    finrank_euclideanSpace_fin
  have hcp : (Matrix.toEuclideanLin A).charpoly = A.charpoly := by
    rw [Matrix.toEuclideanLin_eq_toLin, Matrix.charpoly_toLin]
  rw [hcp] at hsorted
  apply List.ofFn_inj.mp
  rw [← hsorted]
  change (A.charpoly.roots.map id).sort (· ≥ ·) = List.ofFn f
  rw [Multiset.map_id, hroot, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hf.sortedGE_ofFn

theorem OMA.PrimeKrylov.rank_one_interlace : OMA.PrimeKrylov.Interlacing.H2 := by
  intro n A hA k c hc f g hf hg hAf hBg
  let B := A - Matrix.single k k c
  have hB : B.IsHermitian := hA.sub (by simp [Matrix.IsHermitian, Matrix.conjTranspose_single])
  let T := Matrix.toEuclideanLin A
  let S := Matrix.toEuclideanLin B
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hS : S.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hTf : hT.eigenvalues hdim = f := sorted_eigenvalues_eq hA hf hAf
  have hSg : hS.eigenvalues hdim = g := sorted_eigenvalues_eq hB hg hBg
  have hcoord (x : (EuclideanSpace ℝ (Fin n))) : inner ℝ (S x) x = inner ℝ (T x) x - c * (x k)^2 := by
    change inner ℝ (Matrix.toEuclideanLin (A - Matrix.single k k c) x) x = _
    rw [map_sub, LinearMap.sub_apply, inner_sub_left]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanLin_apply,
      Matrix.single_mulVec_eq]
    simp [dotProduct_smul, dotProduct_single, pow_two, mul_comm, mul_left_comm, mul_assoc]
  constructor
  · intro i
    obtain ⟨V, hd, hV⟩ := hS.forall_unit_vector_eigenvalue_le_re_inner hdim i
    obtain ⟨x, hx, hn, hspec⟩ := hT.exists_unit_vector_re_inner_le_eigenvalue hdim i V hd.ge
    have hμ := hV x hx hn
    rw [hSg] at hμ
    rw [hTf] at hspec
    change g i ≤ inner ℝ (S x) x at hμ
    change inner ℝ (T x) x ≤ f i at hspec
    rw [hcoord] at hμ
    linarith [mul_nonneg hc (sq_nonneg (x k))]
  · intro i j hij
    obtain ⟨V, hd, hV⟩ := hT.forall_unit_vector_eigenvalue_le_re_inner hdim j
    let L : (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin n => ℝ) k
    let K := LinearMap.ker L
    have hk : n ≤ finrank ℝ K + 1 := by
      have h := L.finrank_range_add_finrank_ker
      have hr : finrank ℝ L.range ≤ 1 := by simpa using L.range.finrank_le
      change finrank ℝ L.range + finrank ℝ K = finrank ℝ (EuclideanSpace ℝ (Fin n)) at h
      omega
    have hVk : i.val + 1 ≤ finrank ℝ (V ⊓ K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by
      have h : finrank ℝ (V ⊔ K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) +
          finrank ℝ (V ⊓ K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) =
          finrank ℝ V + finrank ℝ K := Submodule.finrank_sup_add_finrank_inf_eq V K
      rw [hd] at h
      have hs : finrank ℝ (V ⊔ K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≤ n := (V ⊔ K).finrank_le.trans hdim.le
      have hij' : i.val < j.val := hij
      omega
    obtain ⟨x, hx, hn, hμ⟩ := hS.exists_unit_vector_re_inner_le_eigenvalue hdim i (V ⊓ K) hVk
    have hspec := hV x hx.1 hn
    have hxk : x k = 0 := hx.2
    rw [hSg] at hμ
    rw [hTf] at hspec
    change inner ℝ (S x) x ≤ g i at hμ
    change f j ≤ inner ℝ (T x) x at hspec
    rw [hcoord, hxk] at hμ
    linarith

/- Order 23 fails the strict alternating-magnitude conclusion. The matrix
acts on two explicit two-dimensional subspaces, giving the opposite golden-ratio roots. -/

namespace OMA.PrimeKrylov

open Matrix

private def U (positive : Bool) : Fin 23 → ℤ :=
  (Pi.single 9 1 - Pi.single 3 1) +
    (if positive then 1 else -1) • (Pi.single 10 1 - Pi.single 4 1)

private def V (positive : Bool) : Fin 23 → ℤ :=
  (Pi.single 20 1 - Pi.single 14 1) +
    (if positive then 1 else -1) • (Pi.single 19 1 - Pi.single 13 1)

private def sign (positive : Bool) : ℤ := if positive then 1 else -1

private theorem multiply_U (positive : Bool) :
    OeisA69191.primeMatrix ℤ 23 *ᵥ U positive = V positive := by
  funext i
  cases positive <;> decide +revert

private theorem multiply_V (positive : Bool) :
    OeisA69191.primeMatrix ℤ 23 *ᵥ V positive = U positive + sign positive • V positive := by
  funext i
  cases positive <;> decide +revert

private theorem map_prime_mulVec {n : ℕ} (u : Fin n → ℤ) :
    (fun i => (↑((OeisA69191.primeMatrix ℤ n *ᵥ u) i) : ℝ)) =
      OeisA69191.primeMatrix ℝ n *ᵥ fun i => (↑(u i) : ℝ) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold OeisA69191.primeMatrix
  split <;> simp

private theorem root_of_eigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} {μ : ℝ} (mul : A *ᵥ x = μ • x) (nz : x ≠ 0) :
    A.charpoly.IsRoot μ := by
  have eigen : Module.End.HasEigenvector A.toLin' μ x :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr mul,nz⟩
  have h := (Module.End.hasEigenvalue_iff_isRoot_charpoly A.toLin' μ).mp
    (Module.End.hasEigenvalue_of_hasEigenvector eigen)
  rwa [Matrix.charpoly_toLin'] at h

private theorem root_of_golden_pair (positive : Bool) {μ : ℝ}
    (hμ : μ^2=1+(sign positive : ℝ)*μ) :
    (OeisA69191.primeMatrix ℝ 23).charpoly.IsRoot μ := by
  let A := OeisA69191.primeMatrix ℝ 23
  let u : Fin 23 → ℝ := fun i => (U positive i : ℝ)
  let v : Fin 23 → ℝ := fun i => (V positive i : ℝ)
  have Au : A *ᵥ u = v := by
    rw [←map_prime_mulVec,multiply_U]
  have Av : A *ᵥ v = u+(sign positive:ℝ)•v := by
    rw [←map_prime_mulVec,multiply_V]
    ext i
    simp [u,v,Pi.smul_apply,smul_eq_mul]
  let x := u+μ•v
  have Ax : A *ᵥ x = μ • x := by
    dsimp [x]
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,Au,Av,smul_add,smul_add,smul_smul,smul_smul]
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have eq := congrArg (fun z : ℝ => z*v i) hμ
    nlinarith only [eq]
  have xnz : x ≠ 0 := by
    intro hz
    have hu : U positive 3 = -1 := by cases positive <;> decide
    have hv : V positive 3 = 0 := by cases positive <;> decide
    have h3 := congrFun hz 3
    simp [x,u,v,hu,hv,Pi.add_apply,Pi.smul_apply] at h3
  exact root_of_eigenvector Ax xnz

theorem two_opposite_nonzero_roots_at_23 :
    ∃ μ : ℝ, 0<μ ∧ (OeisA69191.primeMatrix ℝ 23).charpoly.IsRoot μ ∧
      (OeisA69191.primeMatrix ℝ 23).charpoly.IsRoot (-μ) := by
  let μ : ℝ := (1+Real.sqrt 5)/2
  have hμ : μ^2=1+μ := by
    dsimp [μ]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  refine ⟨μ,by dsimp [μ]; positivity,root_of_golden_pair true ?_,
    root_of_golden_pair false ?_⟩
  · simpa [sign] using hμ
  · simpa [sign] using hμ

/-- The order restriction in Sun's conjecture cannot be lowered to 23. -/
theorem not_spectral_at_23 :
    ¬ ∃ ev : Fin 23 → ℝ,
      (OeisA69191.primeMatrix ℝ 23).charpoly =
        ∏ i : Fin 23, (Polynomial.X - Polynomial.C (ev i)) ∧
      StrictAnti (fun i : Fin 23 => (-1 : ℝ) ^ (i : ℕ) * ev i) ∧
      ∀ i : Fin 23, 0 < (-1 : ℝ) ^ (i : ℕ) * ev i := by
  rintro ⟨ev,hpoly,hanti,hpos⟩
  have abs_eq (i : Fin 23) : |ev i| = (-1:ℝ)^i.val * ev i := by
    have h := abs_of_pos (hpos i)
    simpa [abs_mul,abs_pow] using h
  have mem_ev (x : ℝ) (root : (OeisA69191.primeMatrix ℝ 23).charpoly.IsRoot x) :
      ∃ i, ev i=x := by
    rw [Polynomial.IsRoot,hpoly,Polynomial.eval_prod] at root
    obtain ⟨i,_,h⟩ := Finset.prod_eq_zero_iff.mp root
    exact ⟨i,by simpa [sub_eq_zero,eq_comm] using h⟩
  obtain ⟨μ,hplus,r₁,r₂⟩ := two_opposite_nonzero_roots_at_23
  obtain ⟨i,hi⟩ := mem_ev μ r₁
  obtain ⟨j,hj⟩ := mem_ev (-μ) r₂
  have abs_same : |ev i|=|ev j| := by rw [hi,hj,abs_neg]
  have eqi : i=j := hanti.injective ((abs_eq i).symm.trans (abs_same.trans (abs_eq j)))
  rw [eqi,hj] at hi
  linarith

end OMA.PrimeKrylov

/- A kernel-checked modular inverse certificate at order 24. -/

namespace OMA.PrimeKrylov.Cert24

open Matrix

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def K : Matrix (Fin 24) (Fin 24) (ZMod 7) :=
  Matrix.of ![
  ![1,1,2,3,4,6,6,0,5,0,0,4,4,6,1,0,0,5,5,5,4,5,3,5],
  ![0,1,1,1,2,6,0,3,6,4,6,5,0,3,2,2,6,6,3,2,5,4,4,0],
  ![0,0,4,4,0,4,2,2,1,5,4,6,0,5,0,0,6,4,5,0,4,0,0,0],
  ![0,1,1,2,3,1,3,2,0,3,1,3,0,1,5,3,4,4,4,4,4,4,1,3],
  ![0,0,4,4,5,2,2,0,1,5,6,0,6,2,6,5,3,5,4,6,0,0,1,2],
  ![0,1,1,5,6,3,1,3,3,4,1,2,0,3,0,0,3,1,5,1,0,5,5,5],
  ![0,0,6,6,3,2,5,1,1,2,5,2,2,5,4,1,6,3,3,4,4,2,0,2],
  ![0,0,0,5,5,4,2,5,2,6,3,0,4,3,3,4,3,0,4,6,6,5,4,4],
  ![0,0,4,4,0,4,0,0,1,3,0,2,6,6,6,1,0,2,2,4,4,1,3,3],
  ![0,1,1,2,3,1,3,5,3,5,6,3,2,0,2,2,2,2,5,4,6,3,3,2],
  ![0,0,4,4,1,5,5,6,4,4,5,0,0,6,6,3,0,5,3,4,1,3,0,3],
  ![0,1,1,3,4,0,3,6,3,4,3,3,6,6,3,2,4,0,5,4,1,3,6,3],
  ![0,0,5,5,4,2,2,6,1,2,5,4,1,1,0,6,6,2,2,2,5,5,2,3],
  ![0,0,0,0,0,0,0,5,5,6,4,0,6,3,2,6,1,0,4,5,0,2,0,2],
  ![0,0,4,4,2,6,4,6,4,3,2,1,1,2,4,0,5,1,3,4,3,2,6,6],
  ![0,1,1,4,5,1,5,5,3,4,6,4,6,1,4,5,5,5,3,0,0,1,4,2],
  ![0,0,3,3,6,2,5,4,3,6,0,5,0,4,4,6,3,0,5,4,0,3,3,3],
  ![0,1,1,1,2,3,4,4,4,4,0,5,2,2,6,1,6,1,3,5,5,2,0,5],
  ![0,0,5,5,2,0,4,6,4,0,1,2,1,1,2,3,2,1,5,6,1,0,3,0],
  ![0,0,0,0,0,3,3,4,0,4,1,6,1,3,3,5,4,2,5,4,0,2,5,0],
  ![0,0,4,4,2,6,0,2,6,1,2,3,0,6,3,5,3,2,3,6,2,4,5,6],
  ![0,1,1,4,5,6,3,5,1,0,2,3,0,0,5,6,3,2,0,0,1,4,0,6],
  ![0,0,2,2,1,3,6,0,3,3,2,6,4,4,0,3,4,6,0,3,5,1,3,4],
  ![0,0,0,4,4,0,4,3,3,6,4,5,5,0,3,2,3,3,3,5,4,1,4,5]
  ]

private def I : Matrix (Fin 24) (Fin 24) (ZMod 7) :=
  Matrix.of ![
  ![1,4,6,0,6,4,4,1,3,2,5,4,6,3,3,3,4,0,3,1,6,3,6,5],
  ![0,4,1,3,4,3,6,1,6,6,6,3,1,0,1,6,0,1,4,0,6,3,5,1],
  ![0,1,0,3,5,6,6,1,5,4,1,4,3,2,5,5,4,2,3,6,4,3,2,2],
  ![0,2,4,0,3,2,1,2,0,0,5,4,2,4,3,3,6,2,5,3,0,1,0,3],
  ![0,3,6,0,5,3,5,5,1,3,5,3,0,2,2,2,6,2,2,3,6,5,5,6],
  ![0,0,3,0,0,5,6,4,3,6,3,5,2,0,3,5,5,0,0,5,5,0,2,5],
  ![0,6,5,0,0,5,0,4,2,6,3,3,0,1,0,3,0,2,1,4,1,3,0,0],
  ![0,1,5,5,5,4,4,2,5,2,3,1,2,5,6,2,2,0,1,2,2,6,6,1],
  ![0,5,4,3,1,0,2,0,2,5,2,6,4,4,0,4,6,1,2,5,1,4,6,3],
  ![0,5,1,4,5,6,0,6,6,6,6,6,1,3,5,6,4,5,1,2,1,4,4,5],
  ![0,0,2,0,1,2,0,4,6,2,0,4,6,2,3,4,3,0,5,3,6,2,2,0],
  ![0,1,6,2,5,3,5,0,2,0,1,5,6,2,6,4,2,5,4,0,3,1,2,6],
  ![0,6,6,3,3,2,4,4,5,1,0,4,0,1,1,5,3,6,1,0,1,1,5,3],
  ![0,5,5,0,1,6,1,4,2,4,3,1,2,5,2,1,4,4,0,1,4,0,1,6],
  ![0,6,3,2,3,5,0,0,1,0,5,6,2,1,0,5,1,2,0,5,2,2,4,2],
  ![0,4,5,6,6,6,1,4,5,0,3,6,2,3,5,3,6,2,1,4,2,1,2,6],
  ![0,6,2,1,3,6,2,0,6,1,6,5,3,3,5,1,2,0,1,0,4,1,6,0],
  ![0,2,0,5,3,1,4,3,5,6,6,2,1,2,6,5,4,5,4,0,2,2,6,2],
  ![0,1,3,5,1,1,3,3,1,1,3,6,4,3,6,5,1,6,5,3,6,3,4,4],
  ![0,4,2,4,3,1,5,4,2,2,5,4,2,2,2,4,2,0,2,4,4,2,6,0],
  ![0,1,4,1,3,4,0,0,1,0,5,4,2,5,2,1,2,2,5,1,6,1,4,1],
  ![0,2,6,5,6,5,5,0,3,4,3,4,4,2,4,5,4,1,0,0,3,2,3,3],
  ![0,3,1,6,1,2,2,0,4,4,4,1,3,0,3,6,3,3,0,1,4,3,4,4],
  ![0,4,0,1,0,5,0,0,0,3,0,6,0,0,0,1,0,4,0,6,0,4,0,3]
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem start : K.col 0 = Pi.single (0 : Fin 24) 1 := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step (j : Fin 23) :
    K.col j.succ = OeisA69191.primeMatrix (ZMod 7) 24 *ᵥ K.col j.castSucc := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverse : K*I=1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> decide +revert

theorem no_opposite_24 :
    ∀ x : ℝ, (OeisA69191.primeMatrix ℝ 24).charpoly.IsRoot x →
      ¬ (OeisA69191.primeMatrix ℝ 24).charpoly.IsRoot (-x) := by
  exact no_opposite_prime_root (0 : Fin 24) rfl
    (det_ne_of_mod_inverse (0 : Fin 24) K I start step inverse)

end OMA.PrimeKrylov.Cert24

/- A kernel-checked modular inverse certificate at order 25. -/

namespace OMA.PrimeKrylov.Cert25

open Matrix

private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def K : Matrix (Fin 25) (Fin 25) (ZMod 3) :=
  Matrix.of ![
  ![1,1,0,2,2,0,0,2,2,1,1,1,1,1,2,1,0,1,2,2,0,0,1,2,2],
  ![0,1,1,0,2,2,0,0,2,0,2,2,1,1,1,2,0,0,2,1,1,1,1,1,2],
  ![0,0,1,1,0,2,2,0,0,2,0,2,0,2,1,0,1,0,2,0,1,1,0,1,2],
  ![0,1,1,1,0,1,1,0,1,1,0,1,1,2,1,0,2,1,0,2,0,1,1,0,0],
  ![0,0,1,1,0,2,1,2,1,1,1,1,0,1,2,0,2,1,2,1,2,0,1,1,0],
  ![0,1,1,0,2,1,2,2,2,0,2,2,2,1,0,1,2,0,1,1,1,1,0,2,0],
  ![0,0,0,0,2,2,2,0,0,0,2,0,2,2,2,2,0,0,1,0,0,1,2,1,2],
  ![0,0,0,2,2,0,1,0,2,2,1,1,2,1,2,0,0,0,2,0,1,2,0,2,0],
  ![0,0,1,1,0,2,0,1,1,2,2,1,1,0,1,2,1,0,2,0,1,0,2,1,1],
  ![0,1,1,1,0,2,2,1,1,2,1,0,1,2,1,2,1,2,0,0,1,0,1,0,1],
  ![0,0,1,1,2,1,0,2,0,0,0,2,2,2,2,2,2,0,0,2,1,2,0,0,0],
  ![0,1,1,1,0,0,0,2,1,0,2,0,2,1,2,1,2,0,0,0,0,2,2,1,1],
  ![0,0,2,2,1,2,0,1,0,0,1,2,1,0,1,2,1,1,2,0,0,0,1,1,2],
  ![0,0,0,0,0,2,2,0,1,1,0,2,0,0,2,1,1,0,2,2,0,2,0,2,0],
  ![0,0,1,1,1,0,0,0,1,0,0,0,2,0,0,1,2,0,1,1,0,0,2,1,2],
  ![0,1,1,2,1,0,2,0,0,0,2,2,2,1,1,1,0,0,2,2,1,0,1,2,0],
  ![0,0,0,0,2,2,0,1,0,2,1,0,1,0,0,0,0,0,0,1,0,0,2,1,0],
  ![0,1,1,2,1,2,1,0,1,1,2,2,0,1,2,0,0,1,2,2,2,0,0,2,1],
  ![0,0,2,2,2,0,0,0,1,2,0,1,0,1,1,0,1,1,2,2,2,1,1,0,0],
  ![0,0,0,0,0,1,1,2,1,0,2,1,1,0,1,1,2,2,1,0,0,0,0,1,2],
  ![0,0,1,1,1,0,0,0,1,0,0,0,0,1,0,0,1,0,1,0,2,1,2,1,1],
  ![0,1,1,2,1,1,0,1,0,2,1,0,0,1,0,1,0,0,2,2,0,2,1,1,2],
  ![0,0,2,2,2,0,0,0,1,2,1,2,2,2,0,1,0,1,1,0,1,2,1,1,2],
  ![0,0,0,1,1,0,2,0,1,0,1,0,0,0,0,0,2,1,1,2,1,2,1,2,2],
  ![0,0,0,0,2,2,2,0,2,2,1,0,1,1,1,0,1,0,2,1,0,1,0,2,2]
  ]

private def I : Matrix (Fin 25) (Fin 25) (ZMod 3) :=
  Matrix.of ![
  ![1,2,1,0,0,0,2,1,1,2,0,0,1,0,2,1,2,2,1,0,2,1,0,0,0],
  ![0,1,1,1,2,2,1,2,2,0,1,2,1,2,2,1,0,2,0,0,0,1,2,1,2],
  ![0,0,1,1,1,2,0,2,1,2,2,0,2,1,0,2,2,2,2,2,0,0,0,2,1],
  ![0,0,1,2,0,2,2,2,1,0,0,2,2,0,1,0,1,0,0,0,2,0,0,2,0],
  ![0,0,0,1,0,1,2,2,2,1,2,2,1,2,1,0,2,1,2,1,2,0,1,2,0],
  ![0,0,0,2,0,2,2,2,2,1,0,1,2,1,2,2,1,0,0,1,1,1,0,1,2],
  ![0,2,0,0,1,1,0,0,1,0,2,0,0,1,0,2,0,0,1,1,2,1,2,0,0],
  ![0,2,0,1,1,2,0,1,1,1,0,2,2,0,2,2,1,2,0,2,0,0,2,1,1],
  ![0,2,2,0,1,1,1,1,0,0,2,1,2,0,2,2,1,0,2,1,0,0,0,2,1],
  ![0,0,2,0,1,1,2,1,2,1,2,0,2,1,1,2,2,2,0,0,1,0,1,1,0],
  ![0,2,1,1,1,0,0,1,1,1,2,1,1,0,1,0,1,1,2,0,2,0,2,2,0],
  ![0,1,0,0,1,0,2,1,0,0,2,1,0,0,0,0,0,1,0,2,2,0,2,1,2],
  ![0,2,2,1,0,2,0,0,2,1,1,2,0,2,1,0,2,1,0,0,2,0,2,0,1],
  ![0,1,1,1,2,2,2,0,0,0,1,2,0,2,1,1,0,1,1,0,0,1,1,0,2],
  ![0,2,1,2,2,1,0,0,2,1,0,0,0,0,1,0,0,1,2,2,1,2,2,0,1],
  ![0,2,2,0,2,1,2,0,2,0,1,2,2,1,1,0,2,0,1,1,1,1,0,2,1],
  ![0,0,1,0,2,2,1,0,0,0,2,1,1,0,0,1,0,1,0,1,0,1,1,2,0],
  ![0,2,0,2,0,2,2,2,1,2,0,2,2,1,2,2,0,2,1,2,0,1,0,1,1],
  ![0,1,1,0,1,0,1,2,0,1,0,1,1,2,2,1,0,0,1,2,1,2,0,0,2],
  ![0,0,2,2,1,1,1,1,2,0,2,2,2,2,1,0,2,2,0,2,0,2,0,1,1],
  ![0,2,1,1,0,2,1,0,1,2,1,0,0,2,2,2,0,1,2,2,1,2,1,2,1],
  ![0,1,0,1,2,2,1,1,0,1,0,1,1,1,0,2,1,2,1,0,2,2,2,1,1],
  ![0,0,0,1,0,2,0,2,0,0,2,2,1,0,2,2,1,0,1,1,2,2,1,0,0],
  ![0,0,0,2,1,1,2,1,0,0,1,1,1,0,1,1,1,0,1,2,2,1,0,0,2],
  ![0,0,0,0,2,0,1,0,0,0,2,0,2,0,2,0,2,0,2,0,1,0,0,0,1]
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem start : K.col 0 = Pi.single (0 : Fin 25) 1 := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step (j : Fin 24) :
    K.col j.succ = OeisA69191.primeMatrix (ZMod 3) 25 *ᵥ K.col j.castSucc := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverse : K*I=1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> decide +revert

theorem no_opposite_25 :
    ∀ x : ℝ, (OeisA69191.primeMatrix ℝ 25).charpoly.IsRoot x →
      ¬ (OeisA69191.primeMatrix ℝ 25).charpoly.IsRoot (-x) := by
  exact no_opposite_prime_root (0 : Fin 25) rfl
    (det_ne_of_mod_inverse (0 : Fin 25) K I start step inverse)

end OMA.PrimeKrylov.Cert25

/- A kernel-checked modular inverse certificate at order 26. -/

namespace OMA.PrimeKrylov.Cert26

open Matrix

private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def K : Matrix (Fin 26) (Fin 26) (ZMod 3) :=
  Matrix.of ![
  ![1,1,0,2,2,0,1,1,0,2,1,1,0,0,0,2,2,1,0,2,1,2,0,2,0,0],
  ![0,1,1,0,2,2,0,1,1,2,1,0,1,1,1,1,2,0,2,2,1,0,2,2,1,2],
  ![0,0,1,1,2,1,0,2,0,1,0,2,1,1,0,1,2,1,0,1,1,0,2,1,0,0],
  ![0,1,1,1,0,2,2,1,2,1,2,2,2,2,0,1,1,1,2,0,0,1,1,0,0,2],
  ![0,0,1,1,2,1,0,2,2,0,2,2,1,1,1,2,1,2,1,2,0,1,2,1,0,1],
  ![0,1,1,0,2,1,2,2,0,0,0,0,2,1,0,0,0,0,2,0,1,2,0,1,0,0],
  ![0,0,0,0,2,2,0,1,2,1,0,2,2,0,1,2,2,2,1,2,1,1,0,2,2,1],
  ![0,0,0,2,2,1,2,2,0,2,2,0,1,2,2,2,1,0,0,1,2,2,1,1,0,2],
  ![0,0,1,1,0,2,2,0,2,2,2,0,2,1,0,0,2,1,0,2,1,1,1,2,0,2],
  ![0,1,1,1,0,0,0,2,2,1,2,0,0,0,0,1,0,2,1,2,2,2,0,2,0,1],
  ![0,0,1,1,1,0,1,1,0,2,1,2,2,2,1,2,0,2,2,2,1,2,1,1,0,1],
  ![0,1,1,1,0,0,0,2,2,0,1,0,1,0,2,1,1,0,1,1,2,1,1,1,0,2],
  ![0,0,2,2,1,2,1,2,0,1,0,2,0,2,2,1,1,2,2,2,2,1,0,2,0,2],
  ![0,0,0,0,0,1,1,1,0,2,2,2,0,1,1,2,0,1,1,0,2,2,1,0,2,0],
  ![0,0,1,1,0,2,2,0,1,1,1,0,0,2,2,1,0,1,2,2,1,1,2,0,2,1],
  ![0,1,1,2,1,0,2,2,0,2,2,2,2,2,2,2,0,1,1,0,2,1,1,0,1,2],
  ![0,0,0,0,1,1,2,1,0,2,1,2,1,2,2,2,0,0,2,2,1,0,0,0,2,2],
  ![0,1,1,2,1,0,2,2,0,1,1,1,2,2,2,0,1,1,0,1,2,2,2,0,1,0],
  ![0,0,2,2,2,0,2,2,0,1,2,1,1,1,0,2,0,0,1,2,2,0,2,0,1,1],
  ![0,0,0,0,0,0,0,2,2,2,0,1,1,2,1,1,0,2,0,0,0,2,2,0,2,2],
  ![0,0,1,1,0,2,2,0,0,0,1,1,0,1,1,1,2,0,1,0,0,1,0,0,1,1],
  ![0,1,1,2,1,2,1,2,1,1,0,0,2,1,1,0,0,0,2,2,0,1,1,1,0,0],
  ![0,0,2,2,2,0,1,1,0,2,2,0,2,0,0,0,2,2,1,2,1,1,2,1,2,2],
  ![0,0,0,1,1,1,0,0,0,1,1,1,0,1,0,0,0,0,2,2,0,1,1,0,0,1],
  ![0,0,0,0,2,2,2,0,2,2,2,0,2,2,2,1,1,0,0,2,1,1,2,0,0,2],
  ![0,0,0,2,2,0,1,1,0,0,0,0,0,2,0,1,0,2,0,2,0,1,2,1,0,2]
  ]

private def I : Matrix (Fin 26) (Fin 26) (ZMod 3) :=
  Matrix.of ![
  ![1,0,1,0,1,0,0,0,0,2,1,1,0,2,0,0,1,0,1,0,0,2,1,1,1,2],
  ![0,2,1,2,2,1,1,2,1,1,2,1,0,1,2,1,1,0,2,2,0,2,1,1,2,2],
  ![0,0,0,2,2,0,2,1,2,1,1,2,0,2,2,0,1,1,2,1,1,0,2,2,2,0],
  ![0,2,2,0,0,0,1,0,1,2,2,2,0,2,2,0,2,0,1,2,2,0,2,1,2,1],
  ![0,1,0,1,1,0,0,0,2,0,0,2,1,1,2,0,2,0,2,2,0,2,2,2,0,0],
  ![0,1,1,0,2,2,1,0,2,2,1,0,1,1,0,1,1,2,2,0,2,1,2,0,1,1],
  ![0,0,0,2,2,0,2,2,1,2,2,1,0,1,1,1,0,2,2,0,0,1,1,0,1,2],
  ![0,2,0,2,1,2,1,0,2,0,1,0,1,0,0,1,2,0,2,1,2,2,0,1,0,0],
  ![0,1,0,1,2,1,1,0,1,2,0,0,2,2,0,0,0,2,2,0,0,2,2,1,1,0],
  ![0,2,0,0,2,1,0,2,2,0,0,2,1,2,1,0,0,2,1,2,1,2,1,2,0,1],
  ![0,0,0,2,0,0,1,1,0,0,0,2,0,1,0,0,0,1,2,0,0,1,1,1,2,2],
  ![0,1,0,2,0,1,2,2,0,0,1,2,2,0,1,1,0,0,0,2,2,2,2,2,2,1],
  ![0,0,0,0,0,0,0,0,1,1,1,1,1,0,2,2,2,0,1,0,0,2,2,2,1,0],
  ![0,0,0,0,0,2,2,0,0,2,2,2,1,1,2,1,2,1,1,0,0,1,2,1,0,2],
  ![0,0,0,1,0,0,1,2,1,0,0,1,0,0,2,2,2,1,2,2,1,1,2,0,0,2],
  ![0,0,1,0,0,1,2,1,2,0,0,2,1,2,2,2,2,1,2,1,1,0,0,2,1,0],
  ![0,2,0,0,2,2,1,1,2,0,2,0,1,2,0,2,2,1,0,1,2,2,1,2,1,2],
  ![0,0,2,0,1,1,0,1,2,2,1,0,1,0,1,2,2,2,1,0,0,2,2,0,1,1],
  ![0,1,0,0,1,0,1,1,0,1,1,0,0,1,1,2,1,0,0,2,1,2,1,1,2,0],
  ![0,1,1,0,1,1,2,1,1,0,1,2,2,2,1,1,0,1,2,2,2,0,0,0,0,2],
  ![0,1,2,0,2,2,2,1,0,2,0,1,2,0,1,0,1,2,0,2,0,1,0,2,0,1],
  ![0,2,0,1,0,0,2,1,2,1,2,0,2,1,1,2,2,0,1,0,1,0,0,1,0,0],
  ![0,0,1,2,0,1,0,1,1,0,0,2,0,2,2,1,1,1,1,1,1,2,1,0,1,2],
  ![0,2,2,2,0,2,1,0,0,0,1,1,1,2,0,2,0,2,1,0,1,1,2,1,2,2],
  ![0,1,1,2,0,0,2,2,0,0,2,0,2,2,0,0,0,0,2,2,2,0,1,2,1,2],
  ![0,2,0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,1]
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem start : K.col 0 = Pi.single (0 : Fin 26) 1 := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step (j : Fin 25) :
    K.col j.succ = OeisA69191.primeMatrix (ZMod 3) 26 *ᵥ K.col j.castSucc := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverse : K*I=1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> decide +revert

theorem no_opposite_26 :
    ∀ x : ℝ, (OeisA69191.primeMatrix ℝ 26).charpoly.IsRoot x →
      ¬ (OeisA69191.primeMatrix ℝ 26).charpoly.IsRoot (-x) := by
  exact no_opposite_prime_root (0 : Fin 26) rfl
    (det_ne_of_mod_inverse (0 : Fin 26) K I start step inverse)

end OMA.PrimeKrylov.Cert26

/- A kernel-checked modular inverse certificate at order 27. -/

namespace OMA.PrimeKrylov.Cert27

open Matrix

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def K : Matrix (Fin 27) (Fin 27) (ZMod 5) :=
  Matrix.of ![
  ![1,1,4,2,1,4,4,4,4,2,4,2,4,0,2,1,2,2,2,0,1,2,4,2,3,2,0],
  ![0,1,1,0,3,3,4,1,3,2,1,0,3,0,1,1,0,3,0,1,0,0,1,0,1,2,4],
  ![0,0,4,4,3,0,3,1,1,0,0,2,1,3,1,0,2,2,0,0,2,3,4,4,3,0,3],
  ![0,1,1,2,0,2,4,3,4,3,3,1,2,2,4,2,4,2,0,4,2,2,4,1,3,2,2],
  ![0,0,4,4,4,1,1,2,0,4,4,4,3,3,3,0,1,1,1,1,2,0,2,0,3,0,2],
  ![0,1,1,4,2,3,1,0,1,2,0,0,4,2,3,1,1,0,3,1,0,0,4,2,4,4,4],
  ![0,0,1,1,4,2,1,4,3,3,1,1,1,4,1,2,0,0,0,1,2,1,2,0,2,2,1],
  ![0,0,0,1,1,2,0,2,4,3,4,3,3,0,1,0,4,1,1,4,4,1,0,4,3,0,2],
  ![0,0,4,4,2,4,4,4,3,4,4,0,0,1,0,2,4,3,4,0,4,4,3,4,1,4,2],
  ![0,1,1,1,4,3,2,4,2,0,1,0,3,4,4,2,3,1,4,3,1,3,2,2,0,2,3],
  ![0,0,4,4,4,1,2,3,0,2,0,1,0,1,2,4,0,4,0,2,3,1,0,0,2,0,1],
  ![0,1,1,2,0,2,4,1,2,2,1,3,4,0,1,1,0,1,3,4,2,1,2,4,3,0,0],
  ![0,0,0,0,4,4,1,3,2,4,3,2,2,3,1,2,1,1,3,4,2,0,0,2,1,0,2],
  ![0,0,0,0,0,4,4,0,2,4,3,3,2,0,0,3,1,3,1,3,3,3,3,3,4,0,4],
  ![0,0,4,4,0,2,4,3,3,2,0,0,3,1,4,2,1,4,0,0,4,2,1,2,0,1,1],
  ![0,1,1,2,0,1,3,2,0,2,3,4,3,3,2,0,0,4,4,0,1,3,2,4,3,1,0],
  ![0,0,3,3,3,2,3,0,2,3,2,4,4,1,1,2,3,1,0,0,4,0,2,1,2,0,1],
  ![0,1,1,0,3,4,0,2,2,0,3,4,0,3,0,3,4,4,0,1,3,1,1,3,3,4,0],
  ![0,0,0,0,3,3,1,0,3,4,2,1,1,2,4,2,2,3,0,4,2,3,0,0,4,3,0],
  ![0,0,0,0,0,3,3,1,0,1,2,3,1,1,3,0,3,4,0,2,2,2,2,1,1,3,3],
  ![0,0,4,4,4,1,4,0,0,3,4,2,2,1,2,0,3,0,0,3,2,0,1,4,4,0,4],
  ![0,1,1,3,1,2,2,2,4,1,1,0,2,3,4,1,3,0,4,2,2,2,2,0,2,3,0],
  ![0,0,2,2,0,1,4,1,1,4,1,4,1,1,3,1,0,2,4,3,4,0,3,4,2,2,0],
  ![0,0,0,0,0,3,3,1,0,1,2,3,1,2,4,3,4,2,3,3,3,1,4,4,2,4,2],
  ![0,0,1,1,3,1,4,4,0,3,0,1,2,0,3,4,3,2,1,4,2,0,4,0,4,3,4],
  ![0,0,0,2,2,0,1,3,0,0,0,2,1,1,0,4,2,2,0,0,0,0,0,3,0,3,3],
  ![0,0,4,4,2,4,1,1,4,1,2,3,3,0,1,4,2,3,4,4,3,4,3,4,4,2,3]
  ]

private def I : Matrix (Fin 27) (Fin 27) (ZMod 5) :=
  Matrix.of ![
  ![1,3,4,2,3,2,0,1,4,0,4,1,1,2,4,3,4,0,4,4,3,3,3,4,4,3,3],
  ![0,1,2,2,2,2,0,1,0,1,0,1,1,1,0,3,0,4,3,1,4,2,3,4,1,4,0],
  ![0,2,0,2,4,1,2,0,2,4,3,0,0,3,4,4,3,3,2,0,0,4,3,0,2,1,0],
  ![0,3,2,1,1,0,4,0,1,0,3,4,4,0,3,3,4,3,0,2,3,1,2,3,3,1,0],
  ![0,3,3,0,3,3,3,1,2,0,2,3,3,0,0,0,3,4,4,0,3,2,2,1,4,0,2],
  ![0,2,0,0,2,3,3,1,3,4,4,3,1,2,0,1,1,0,0,1,3,2,4,0,3,2,0],
  ![0,1,1,1,4,1,1,3,0,3,1,3,3,1,0,3,3,1,1,2,2,2,3,0,3,0,1],
  ![0,4,4,3,2,0,2,1,1,2,0,4,0,3,0,3,3,3,0,1,3,1,3,3,1,2,3],
  ![0,1,0,2,1,1,0,2,2,2,1,3,4,2,2,0,0,4,3,0,0,2,0,2,4,3,3],
  ![0,0,0,2,0,2,0,3,3,0,2,4,4,2,4,2,1,2,4,2,0,3,3,2,1,2,1],
  ![0,0,1,4,2,1,0,3,3,0,2,1,1,2,2,1,4,1,4,2,2,2,1,1,2,0,4],
  ![0,2,3,4,1,3,4,2,0,1,4,3,2,2,0,4,1,1,0,0,2,2,3,3,1,1,4],
  ![0,4,1,2,2,1,2,1,1,3,2,0,2,0,1,2,3,4,3,1,4,4,1,2,1,1,3],
  ![0,3,3,4,4,2,1,3,3,1,2,0,0,4,0,3,1,1,0,0,3,1,1,1,2,3,3],
  ![0,0,2,4,1,4,3,3,0,0,4,0,3,1,0,1,2,4,4,3,3,2,3,0,1,0,1],
  ![0,4,2,4,0,3,3,2,0,4,0,2,1,3,2,1,4,0,2,1,4,2,0,2,1,1,3],
  ![0,0,3,0,3,2,4,3,3,0,0,3,2,4,4,1,4,2,0,1,0,2,4,0,1,0,2],
  ![0,1,4,0,4,1,3,2,0,2,4,3,0,1,3,2,1,4,4,0,0,2,3,4,2,3,4],
  ![0,2,1,3,1,2,3,0,3,1,3,1,0,2,4,1,0,4,1,1,1,1,4,4,0,4,3],
  ![0,3,2,1,4,0,3,3,3,2,0,1,0,4,0,0,2,3,2,0,3,0,3,4,0,3,3],
  ![0,1,2,1,4,1,4,4,0,4,0,4,4,2,2,0,1,0,3,2,2,4,3,4,4,3,2],
  ![0,4,2,4,4,1,3,0,3,2,0,1,4,3,2,3,2,3,4,0,1,2,2,1,1,1,2],
  ![0,2,2,1,4,0,4,3,3,4,1,0,3,0,0,0,2,1,3,1,0,2,0,1,2,0,2],
  ![0,4,0,2,0,3,4,2,2,2,3,0,3,0,2,2,4,4,4,0,0,3,1,2,0,1,1],
  ![0,2,1,1,2,1,1,0,3,2,0,0,4,0,2,4,4,0,1,2,4,0,0,1,2,2,3],
  ![0,3,2,4,4,4,0,0,0,3,1,0,4,0,3,1,1,0,0,3,3,0,2,4,4,3,3],
  ![0,0,3,0,1,0,0,0,0,0,4,0,1,0,2,0,4,0,0,0,2,0,3,0,1,0,2]
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem start : K.col 0 = Pi.single (0 : Fin 27) 1 := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step (j : Fin 26) :
    K.col j.succ = OeisA69191.primeMatrix (ZMod 5) 27 *ᵥ K.col j.castSucc := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverse : K*I=1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> decide +revert

theorem no_opposite_27 :
    ∀ x : ℝ, (OeisA69191.primeMatrix ℝ 27).charpoly.IsRoot x →
      ¬ (OeisA69191.primeMatrix ℝ 27).charpoly.IsRoot (-x) := by
  exact no_opposite_prime_root (0 : Fin 27) rfl
    (det_ne_of_mod_inverse (0 : Fin 27) K I start step inverse)

end OMA.PrimeKrylov.Cert27

/- A kernel-checked modular inverse certificate at order 28. -/

namespace OMA.PrimeKrylov.Cert28

open Matrix

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def K : Matrix (Fin 28) (Fin 28) (ZMod 5) :=
  Matrix.of ![
  ![1,1,0,4,3,3,1,0,3,1,4,3,1,2,3,2,3,1,0,3,1,1,2,1,1,2,4,1],
  ![0,1,1,4,3,4,0,2,0,2,2,3,1,3,0,1,0,1,0,0,0,2,0,3,3,0,1,2],
  ![0,0,0,0,3,3,3,0,4,1,2,4,2,3,0,1,2,3,1,4,0,0,3,4,1,1,1,1],
  ![0,1,1,4,3,4,0,0,3,1,3,2,1,0,4,2,4,4,4,2,1,4,4,0,3,2,0,2],
  ![0,0,4,4,3,4,2,4,2,3,0,0,4,4,0,0,2,3,3,2,2,4,1,4,2,4,2,2],
  ![0,1,1,2,1,2,0,1,1,1,3,4,1,1,0,2,3,1,0,3,3,2,4,3,1,2,0,2],
  ![0,0,1,1,4,3,3,4,2,1,0,0,2,0,4,3,2,0,1,3,4,3,1,1,2,0,0,1],
  ![0,0,0,4,4,1,2,0,4,4,2,2,1,1,2,4,1,3,3,0,1,2,4,2,1,3,0,0],
  ![0,0,0,0,0,0,3,3,2,4,3,1,0,3,3,4,2,1,1,1,2,3,3,0,0,4,3,3],
  ![0,1,1,1,0,2,1,0,0,3,4,3,4,2,4,1,0,3,1,2,2,2,3,2,2,0,4,3],
  ![0,0,4,4,0,1,3,3,1,1,3,3,0,2,0,3,0,1,0,4,2,4,4,3,1,4,0,2],
  ![0,1,1,0,4,4,4,4,2,4,4,3,3,0,2,0,0,4,1,1,3,3,0,1,2,0,3,1],
  ![0,0,1,1,4,3,1,2,4,0,1,4,4,2,0,3,2,2,0,0,4,3,3,0,4,1,2,0],
  ![0,0,0,3,3,3,0,0,2,3,4,0,0,1,1,4,0,3,0,4,3,1,2,0,2,0,1,2],
  ![0,0,0,0,3,3,1,3,3,2,4,2,1,1,0,2,2,1,2,3,2,4,0,4,2,2,3,4],
  ![0,1,1,2,1,1,4,1,2,2,4,0,4,3,2,0,0,2,3,4,0,0,0,3,4,3,1,4],
  ![0,0,3,3,2,4,4,2,2,4,1,0,4,2,3,4,3,2,3,3,0,3,3,4,0,0,2,1],
  ![0,1,1,4,3,4,0,3,1,0,4,0,0,2,4,4,4,1,4,3,3,1,0,2,4,4,2,1],
  ![0,0,1,1,3,2,4,1,3,1,2,4,2,1,4,3,0,1,4,1,3,2,3,3,4,2,1,0],
  ![0,0,0,2,2,2,0,3,1,0,1,2,4,1,0,4,4,4,3,1,3,0,4,2,1,2,1,3],
  ![0,0,4,4,0,1,3,3,1,1,3,3,0,2,0,3,0,1,2,1,1,1,4,4,0,2,1,0],
  ![0,1,1,3,2,2,4,2,2,0,3,4,1,3,0,0,2,3,3,0,4,4,2,0,4,4,3,4],
  ![0,0,2,2,2,0,0,3,1,0,2,3,4,2,1,3,0,3,1,1,3,3,2,2,2,3,0,4],
  ![0,0,0,2,2,3,1,4,1,4,4,1,1,0,1,2,1,4,1,2,0,1,3,3,4,4,0,2],
  ![0,0,2,2,4,2,2,3,1,3,3,3,2,1,1,0,4,3,0,2,1,3,2,1,0,1,2,2],
  ![0,0,0,4,4,1,2,3,2,2,2,1,2,2,0,0,4,1,3,4,1,4,1,3,2,4,0,0],
  ![0,0,4,4,0,1,2,2,4,0,3,0,1,1,2,1,2,2,3,4,2,0,3,4,3,2,1,3],
  ![0,1,1,4,3,0,1,0,2,0,2,4,1,2,3,1,0,0,2,3,4,3,1,1,3,2,3,1]
  ]

private def I : Matrix (Fin 28) (Fin 28) (ZMod 5) :=
  Matrix.of ![
  ![1,1,3,1,1,3,1,3,0,3,0,1,2,4,0,0,1,1,2,4,4,2,2,0,0,2,1,2],
  ![0,3,1,4,4,0,2,4,4,3,3,3,3,4,1,0,4,3,4,2,2,2,3,4,4,0,2,3],
  ![0,3,2,0,3,3,2,4,1,3,3,2,0,0,2,4,1,4,1,3,4,1,4,4,1,4,0,0],
  ![0,2,1,3,2,3,0,1,0,2,1,2,2,4,2,3,2,4,3,3,4,0,4,4,0,3,2,1],
  ![0,3,2,0,4,3,2,2,4,2,0,0,0,3,1,4,2,3,0,0,4,3,1,3,4,0,0,2],
  ![0,0,3,3,2,0,2,0,2,1,0,1,4,3,0,1,0,2,2,0,1,0,4,1,3,2,4,2],
  ![0,4,0,0,3,0,4,3,2,3,1,3,2,1,0,0,2,4,3,0,1,0,3,1,2,1,0,1],
  ![0,4,0,1,4,4,1,1,0,4,4,2,2,0,0,3,1,2,1,2,0,1,0,4,4,1,2,4],
  ![0,1,4,4,0,1,4,3,4,0,3,4,0,3,0,1,2,2,4,2,2,2,3,4,0,1,0,0],
  ![0,2,4,1,2,4,0,0,4,3,0,2,1,4,4,1,2,1,3,3,2,2,2,1,1,1,2,4],
  ![0,0,4,1,3,1,0,1,0,4,4,0,3,2,0,4,0,2,2,3,0,2,4,3,2,3,0,1],
  ![0,4,0,4,1,2,0,3,0,4,1,3,4,4,0,2,0,0,1,0,0,0,4,0,0,2,1,1],
  ![0,4,1,0,3,4,2,4,2,1,0,2,4,4,3,0,2,0,2,3,2,4,2,4,4,4,1,0],
  ![0,3,2,2,2,4,0,3,2,3,1,3,0,3,0,4,4,1,0,3,1,3,1,3,2,3,4,2],
  ![0,2,1,2,2,1,0,4,4,1,0,4,2,1,0,4,3,1,0,2,4,1,2,2,2,2,3,4],
  ![0,2,2,0,3,0,3,3,3,1,1,4,1,4,0,3,3,3,1,2,2,2,3,0,1,1,1,0],
  ![0,1,3,2,2,4,2,0,2,3,4,2,3,2,2,3,4,4,4,4,1,0,4,4,4,1,0,1],
  ![0,3,1,4,0,3,1,0,3,3,4,3,2,2,4,1,0,3,1,0,1,2,2,1,4,2,1,3],
  ![0,4,3,1,4,3,1,4,4,2,2,1,2,4,4,0,0,2,1,1,3,1,0,3,3,4,1,1],
  ![0,2,3,1,4,4,4,0,2,0,1,4,1,3,4,2,2,4,0,0,0,1,0,4,2,3,0,2],
  ![0,1,2,2,1,1,4,1,1,2,0,3,3,0,1,4,0,4,4,3,0,1,0,1,2,3,4,2],
  ![0,0,0,0,1,0,1,4,4,3,2,0,4,1,2,2,0,3,4,1,2,3,0,1,1,2,1,4],
  ![0,0,2,2,0,0,4,0,3,4,3,1,1,3,1,2,1,1,3,0,3,1,2,1,4,0,2,4],
  ![0,4,4,2,4,0,3,0,3,2,1,1,1,0,0,2,1,1,0,2,4,3,4,4,0,0,1,0],
  ![0,0,2,1,1,2,0,0,2,0,0,2,0,4,3,4,1,0,2,2,0,3,2,1,0,0,3,3],
  ![0,4,4,4,0,0,2,0,0,1,4,2,4,3,2,4,3,2,3,2,1,4,4,0,0,0,1,4],
  ![0,1,1,0,0,3,3,0,0,4,1,1,1,3,3,2,2,3,2,1,4,3,1,4,0,0,4,3],
  ![0,4,0,0,0,2,0,0,0,1,0,4,0,2,0,3,0,2,0,4,0,2,0,1,0,0,0,2]
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem start : K.col 0 = Pi.single (0 : Fin 28) 1 := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step (j : Fin 27) :
    K.col j.succ = OeisA69191.primeMatrix (ZMod 5) 28 *ᵥ K.col j.castSucc := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverse : K*I=1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> decide +revert

theorem no_opposite_28 :
    ∀ x : ℝ, (OeisA69191.primeMatrix ℝ 28).charpoly.IsRoot x →
      ¬ (OeisA69191.primeMatrix ℝ 28).charpoly.IsRoot (-x) := by
  exact no_opposite_prime_root (0 : Fin 28) rfl
    (det_ne_of_mod_inverse (0 : Fin 28) K I start step inverse)

end OMA.PrimeKrylov.Cert28

/- A kernel-checked modular inverse certificate at order 29. -/

namespace OMA.PrimeKrylov.Cert29

open Matrix

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def K : Matrix (Fin 29) (Fin 29) (ZMod 7) :=
  Matrix.of ![
  ![1,1,3,5,0,6,2,2,4,5,2,4,5,0,1,0,5,0,6,2,2,2,5,2,0,5,0,3,6],
  ![0,1,1,5,0,2,5,0,4,3,0,2,3,3,5,3,2,3,5,1,3,2,3,1,1,4,2,1,3],
  ![0,0,5,5,0,3,5,5,0,3,3,2,6,6,3,1,6,6,0,6,2,4,0,0,1,6,3,1,5],
  ![0,1,1,5,0,3,6,3,2,4,0,0,3,0,2,0,1,4,2,5,6,4,4,6,6,1,0,6,3],
  ![0,0,4,4,2,3,0,4,6,6,5,5,2,4,0,1,5,0,4,6,2,6,0,6,1,5,4,1,0],
  ![0,1,1,0,2,4,4,4,5,3,1,2,4,6,1,3,1,2,1,5,1,4,5,0,1,5,2,5,5],
  ![0,0,6,6,4,2,1,2,5,0,6,5,3,0,3,1,3,2,0,0,4,5,1,6,2,1,3,0,5],
  ![0,0,0,4,4,5,6,4,0,3,4,3,4,0,3,0,1,2,6,1,6,5,5,4,1,6,3,2,0],
  ![0,0,5,5,2,5,4,1,2,3,1,4,0,4,3,5,1,5,2,0,1,2,0,6,0,5,6,3,6],
  ![0,1,1,4,6,3,4,0,6,1,5,5,5,4,6,2,3,0,2,2,5,5,2,1,1,5,1,2,1],
  ![0,0,4,4,3,4,4,3,2,3,0,6,5,1,4,2,3,5,0,6,6,0,5,2,5,5,1,5,1],
  ![0,1,1,1,3,1,3,3,5,2,5,4,1,4,1,3,1,6,3,2,0,5,3,2,3,2,5,6,6],
  ![0,0,6,6,4,2,0,1,4,4,2,6,2,5,6,5,4,2,1,2,0,5,6,1,1,2,1,6,5],
  ![0,0,0,3,3,2,1,3,0,6,5,1,4,3,1,0,5,5,2,4,0,6,4,0,4,0,4,6,4],
  ![0,0,5,5,5,1,3,6,3,2,5,3,4,0,1,2,1,4,2,2,3,4,2,2,4,0,3,3,1],
  ![0,1,1,5,0,5,1,2,5,2,3,4,3,1,5,3,1,2,1,4,1,2,1,5,4,2,3,1,2],
  ![0,0,3,3,4,3,6,0,4,2,4,3,4,2,3,0,3,6,1,1,1,5,6,3,2,0,5,1,5],
  ![0,1,1,0,2,5,5,3,6,1,4,0,5,4,6,2,2,4,0,6,3,6,2,3,5,4,1,4,0],
  ![0,0,6,6,1,6,2,4,2,6,5,5,1,5,5,1,5,4,1,2,2,2,1,6,3,3,5,6,0],
  ![0,0,0,6,6,2,0,5,2,3,6,5,0,0,1,0,2,3,1,6,1,3,4,1,1,4,4,4,2],
  ![0,0,4,4,5,6,5,1,2,5,3,2,2,5,4,6,4,1,2,4,1,1,0,3,4,4,6,1,5],
  ![0,1,1,1,3,3,5,1,0,6,5,1,6,2,1,4,3,5,6,2,6,3,1,5,3,2,0,2,2],
  ![0,0,2,2,1,5,0,2,4,4,4,6,5,2,6,4,0,3,4,2,6,4,2,3,5,2,5,3,4],
  ![0,0,0,2,2,3,0,6,5,2,0,1,6,0,6,2,6,2,6,5,0,6,4,4,4,0,3,4,0],
  ![0,0,0,0,0,0,5,5,2,5,0,4,1,1,1,2,0,4,3,3,4,6,3,6,3,3,0,0,0],
  ![0,0,0,1,1,6,1,4,2,6,0,3,5,1,6,6,3,1,4,6,0,1,1,1,0,4,2,0,0],
  ![0,0,4,4,1,2,2,4,3,0,4,5,6,2,5,5,0,3,4,3,0,2,2,5,1,3,6,2,6],
  ![0,1,1,2,4,5,2,0,3,3,0,4,0,5,0,6,2,1,4,1,3,0,4,3,2,5,3,4,1],
  ![0,0,3,3,1,0,4,6,5,6,3,4,4,2,0,1,3,3,1,1,5,5,2,0,0,4,2,4,2]
  ]

private def I : Matrix (Fin 29) (Fin 29) (ZMod 7) :=
  Matrix.of ![
  ![1,2,6,4,5,6,3,3,2,2,3,4,5,6,2,2,0,6,6,6,1,1,5,1,6,2,4,0,4],
  ![0,4,0,5,2,6,6,2,0,1,5,0,2,6,0,0,0,6,6,4,4,1,6,2,6,4,5,6,0],
  ![0,1,6,6,4,0,1,1,0,1,5,6,4,4,0,1,1,6,2,3,4,4,4,6,1,5,5,3,0],
  ![0,4,0,6,5,4,0,1,2,6,5,3,4,0,5,4,3,5,1,2,5,2,6,6,5,5,3,1,1],
  ![0,2,4,4,5,6,5,4,3,0,4,3,3,0,4,2,6,2,2,4,3,2,3,4,6,5,0,0,3],
  ![0,5,6,0,6,5,0,0,5,5,1,2,0,6,0,3,1,6,5,3,1,1,0,4,5,3,4,1,6],
  ![0,2,1,1,1,4,1,4,3,3,4,5,5,3,5,1,3,2,6,2,5,6,3,6,2,5,5,4,6],
  ![0,5,5,5,0,6,0,4,6,1,6,6,5,0,0,5,6,2,6,6,5,4,5,6,3,6,4,1,5],
  ![0,4,5,2,0,0,1,1,6,4,4,0,2,5,0,5,6,0,3,6,2,5,1,0,6,0,3,1,0],
  ![0,4,4,3,3,6,2,6,0,4,1,5,6,0,5,1,4,6,2,4,5,3,0,0,5,1,6,3,4],
  ![0,0,6,4,1,2,2,3,4,2,6,5,3,2,2,2,2,2,5,6,0,2,2,6,4,4,5,2,6],
  ![0,4,5,1,0,2,0,4,3,0,2,3,6,6,2,2,3,2,3,5,4,1,1,4,4,3,2,6,0],
  ![0,3,1,0,3,0,2,5,3,4,4,1,1,6,6,6,1,0,5,0,2,1,1,4,4,5,0,6,5],
  ![0,0,6,0,4,2,5,3,5,2,0,4,6,5,4,4,0,5,5,1,2,1,5,6,1,0,3,3,0],
  ![0,2,5,5,4,5,4,0,2,0,4,4,2,3,0,1,0,0,2,4,1,2,3,0,6,1,0,2,5],
  ![0,0,2,3,6,5,4,2,5,2,6,4,3,0,4,6,4,5,0,1,1,5,1,4,2,4,6,5,3],
  ![0,5,6,2,1,0,0,4,2,3,3,3,1,0,0,0,3,1,2,4,0,2,3,6,1,5,5,5,1],
  ![0,0,4,1,0,5,5,0,1,0,4,5,5,1,2,1,2,6,2,6,1,0,0,6,5,5,6,3,6],
  ![0,2,2,1,1,1,0,3,1,3,3,6,3,5,5,0,1,0,1,6,2,0,6,6,5,2,5,1,1],
  ![0,3,3,3,1,3,4,5,2,2,2,3,1,0,1,5,0,0,5,6,6,4,4,6,3,6,3,5,5],
  ![0,1,1,4,0,1,0,1,6,4,3,1,4,4,3,4,4,6,3,4,4,6,4,2,2,5,5,1,5],
  ![0,0,0,1,5,6,5,6,6,5,4,4,5,3,0,3,0,1,6,4,5,4,5,5,5,3,5,4,4],
  ![0,5,0,3,6,3,0,3,4,5,6,4,1,6,0,4,0,1,2,4,1,2,3,2,4,1,4,1,0],
  ![0,3,6,1,2,0,0,0,6,6,6,1,4,0,5,0,4,0,4,3,4,2,4,0,4,3,2,1,5],
  ![0,3,0,5,5,6,1,1,2,6,2,4,4,5,0,4,0,5,3,3,4,1,3,5,6,2,6,1,5],
  ![0,3,5,5,3,2,6,2,5,5,2,1,4,4,1,5,4,3,6,0,3,5,0,6,1,5,5,6,3],
  ![0,3,4,5,0,4,3,5,3,2,3,6,3,1,1,1,5,4,0,5,3,3,0,2,2,0,3,0,2],
  ![0,4,1,2,5,3,1,2,4,5,6,1,0,6,1,6,1,3,3,2,3,4,0,5,5,0,4,0,6],
  ![0,0,6,0,2,0,6,0,3,0,1,0,0,0,6,0,6,0,4,0,4,0,0,0,2,0,3,0,1]
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem start : K.col 0 = Pi.single (0 : Fin 29) 1 := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step (j : Fin 28) :
    K.col j.succ = OeisA69191.primeMatrix (ZMod 7) 29 *ᵥ K.col j.castSucc := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverse : K*I=1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> decide +revert

theorem no_opposite_29 :
    ∀ x : ℝ, (OeisA69191.primeMatrix ℝ 29).charpoly.IsRoot x →
      ¬ (OeisA69191.primeMatrix ℝ 29).charpoly.IsRoot (-x) := by
  exact no_opposite_prime_root (0 : Fin 29) rfl
    (det_ne_of_mod_inverse (0 : Fin 29) K I start step inverse)

end OMA.PrimeKrylov.Cert29

/- A kernel-checked modular inverse certificate at order 30. -/

namespace OMA.PrimeKrylov.Cert30

open Matrix

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def K : Matrix (Fin 30) (Fin 30) (ZMod 5) :=
  Matrix.of ![
  ![1,1,1,1,3,0,0,0,0,4,0,2,2,2,4,4,4,1,2,0,1,2,0,0,3,2,2,4,2,1],
  ![0,1,1,1,1,4,1,0,0,3,4,1,1,3,4,1,0,2,1,2,0,1,1,4,4,3,1,3,3,4],
  ![0,0,0,0,3,3,4,4,4,0,0,2,4,4,4,0,4,0,1,3,3,1,2,3,1,2,0,1,2,2],
  ![0,1,1,2,2,3,0,0,2,1,3,4,1,0,0,3,1,2,1,4,0,2,4,0,2,0,2,1,4,0],
  ![0,0,4,4,4,4,4,2,1,1,0,0,0,1,0,3,4,0,1,0,1,0,1,4,0,3,2,4,1,3],
  ![0,1,1,3,3,3,0,3,2,0,0,4,2,0,0,3,0,0,2,1,3,3,0,0,3,0,2,1,4,2],
  ![0,0,2,2,3,3,4,3,4,1,2,4,3,4,1,0,4,2,0,4,0,3,0,1,4,4,4,4,4,2],
  ![0,0,0,0,0,1,1,1,1,1,3,3,3,2,2,4,1,0,3,0,3,0,0,0,3,1,4,1,1,0],
  ![0,0,0,0,2,2,2,2,3,2,3,3,3,0,4,0,4,4,1,4,4,3,3,3,0,4,4,2,2,0],
  ![0,1,1,4,4,4,1,3,4,4,4,1,2,3,4,3,1,4,4,0,0,0,1,3,2,0,0,3,0,2],
  ![0,0,0,0,1,1,0,0,2,4,1,4,4,3,4,0,2,0,1,1,2,3,4,3,1,1,3,1,3,0],
  ![0,1,1,3,3,3,0,2,1,0,0,1,2,1,3,2,3,3,0,4,0,1,3,0,2,4,4,3,4,4],
  ![0,0,2,2,3,3,3,2,2,4,1,1,0,4,4,0,1,2,1,4,2,2,3,0,1,2,0,3,2,0],
  ![0,0,0,4,4,4,4,0,3,1,1,4,1,4,3,2,3,3,2,0,2,2,1,2,3,0,1,0,4,3],
  ![0,0,0,0,4,4,4,4,4,2,1,1,3,3,2,3,4,3,1,0,1,4,0,4,3,4,3,2,0,4],
  ![0,1,1,0,0,0,2,3,1,1,1,4,3,2,0,2,2,2,0,2,0,0,4,0,0,1,1,3,0,1],
  ![0,0,4,4,3,3,4,2,1,4,0,2,2,3,2,2,4,2,2,2,3,0,3,0,0,2,1,2,1,3],
  ![0,1,1,2,2,0,2,2,4,3,4,1,3,2,2,0,4,3,2,4,3,1,0,2,4,1,4,1,1,1],
  ![0,0,1,1,2,2,0,2,3,0,4,0,4,3,0,0,1,4,1,3,0,0,2,0,3,3,0,1,3,2],
  ![0,0,0,0,0,2,2,0,0,4,3,1,2,1,4,2,2,2,1,0,2,3,0,2,2,0,1,4,1,0],
  ![0,0,4,4,1,1,0,3,1,0,2,0,4,3,3,1,0,2,0,2,2,3,0,1,4,1,1,4,1,3],
  ![0,1,1,0,0,1,3,3,1,4,1,1,3,2,1,0,1,1,2,3,0,1,2,2,1,3,2,0,3,1],
  ![0,0,3,3,0,0,0,1,1,0,1,1,1,2,2,3,2,4,1,0,1,3,2,3,0,4,3,0,0,3],
  ![0,0,0,0,0,1,1,2,2,2,4,3,0,3,3,4,4,1,4,0,1,3,1,4,0,0,3,0,1,2],
  ![0,0,2,2,1,1,3,2,4,2,4,3,3,1,1,3,4,1,3,2,3,2,2,2,1,4,1,1,4,0],
  ![0,0,0,1,1,3,3,1,3,0,4,3,4,0,1,3,0,4,1,0,3,0,3,3,4,3,0,2,0,4],
  ![0,0,4,4,2,2,0,3,2,3,4,0,3,4,3,1,1,4,4,0,3,2,3,4,4,2,2,1,1,2],
  ![0,1,1,1,1,3,0,1,1,0,4,3,2,4,2,4,0,2,0,0,1,4,4,2,2,2,1,0,4,0],
  ![0,0,4,4,1,1,2,0,0,4,0,2,3,1,0,1,0,0,4,3,1,3,3,2,2,0,0,2,1,0],
  ![0,1,1,1,1,4,1,3,3,0,1,0,1,0,4,2,0,2,1,1,4,0,1,0,4,1,0,3,1,3]
  ]

private def I : Matrix (Fin 30) (Fin 30) (ZMod 5) :=
  Matrix.of ![
  ![1,1,3,1,3,3,2,3,3,3,3,1,0,4,1,0,2,1,2,4,0,2,3,0,2,2,2,2,2,0],
  ![0,1,1,3,4,2,2,4,4,3,3,0,3,4,1,2,4,2,4,0,2,1,3,1,4,4,2,2,0,0],
  ![0,3,2,3,0,1,2,3,1,2,0,1,3,3,3,1,1,4,4,1,4,3,4,0,0,4,1,1,4,1],
  ![0,0,3,2,4,0,3,0,2,1,4,1,4,3,2,4,2,4,0,1,0,3,3,2,2,0,3,1,3,4],
  ![0,3,1,4,3,3,1,4,2,1,2,2,2,0,1,1,3,4,1,2,0,2,1,1,2,2,1,1,2,4],
  ![0,3,3,2,0,4,0,1,2,1,1,0,3,4,2,2,1,1,3,3,2,4,0,4,3,1,3,4,4,4],
  ![0,4,3,3,4,2,1,3,0,0,3,4,2,2,2,0,3,1,4,2,4,1,3,2,3,2,2,2,2,3],
  ![0,4,2,4,0,2,4,4,1,0,0,2,1,2,0,4,3,0,2,0,0,4,0,2,2,3,4,2,4,3],
  ![0,1,0,2,2,4,4,3,0,1,0,4,2,1,3,4,4,2,1,2,1,1,0,2,4,3,4,0,0,1],
  ![0,3,2,3,2,3,4,2,1,2,4,3,3,0,4,3,4,0,1,3,4,3,0,1,0,0,0,4,0,1],
  ![0,0,4,2,1,3,4,0,1,3,1,3,4,4,4,0,3,0,1,0,2,0,4,1,2,1,4,2,3,2],
  ![0,3,1,0,2,4,4,3,2,1,3,0,0,1,3,1,1,4,0,0,0,1,2,3,1,3,1,2,2,4],
  ![0,2,4,3,1,2,4,1,0,0,4,3,3,4,3,4,2,0,4,3,0,0,0,0,2,0,2,4,2,2],
  ![0,4,1,0,2,3,0,2,2,3,2,2,0,2,1,0,1,4,1,1,4,3,0,2,0,2,1,0,3,1],
  ![0,0,1,2,3,2,3,2,1,1,2,0,2,3,3,4,4,3,1,0,2,1,1,1,4,1,1,3,2,4],
  ![0,1,3,4,2,2,2,1,0,2,3,2,0,0,1,2,3,1,0,0,2,4,1,4,3,2,0,4,1,3],
  ![0,4,4,0,0,3,4,1,4,2,4,3,3,3,0,3,3,3,3,4,0,4,0,1,1,4,3,2,3,1],
  ![0,3,0,1,2,1,2,4,0,3,3,0,1,4,2,4,1,0,2,4,0,3,1,4,4,4,0,2,1,3],
  ![0,4,0,2,2,2,0,4,4,0,0,4,1,0,3,2,1,0,2,1,4,3,2,2,3,1,1,1,3,2],
  ![0,3,4,3,4,2,2,2,2,2,0,2,3,3,3,4,1,3,3,2,0,2,4,3,0,4,2,2,3,2],
  ![0,3,0,3,2,1,1,1,3,1,4,3,3,1,4,2,2,4,3,1,2,1,1,0,4,1,0,1,1,1],
  ![0,0,1,1,4,0,3,1,4,1,2,1,4,4,3,2,1,0,3,1,1,1,0,0,3,1,3,4,4,0],
  ![0,1,3,2,0,1,1,1,4,2,2,3,3,4,2,2,1,0,2,4,2,3,3,1,0,3,1,2,0,4],
  ![0,3,1,0,2,0,4,3,4,4,4,3,2,4,4,3,2,3,0,4,4,2,0,1,3,3,0,4,0,3],
  ![0,1,2,1,1,4,3,2,1,3,1,1,0,1,3,0,1,4,3,3,2,4,4,3,0,1,3,4,4,3],
  ![0,4,1,1,1,3,3,4,4,3,2,3,2,2,1,2,0,3,4,4,2,3,1,0,3,2,1,0,4,3],
  ![0,2,4,2,4,4,2,0,1,1,3,0,3,3,4,1,0,0,1,0,3,1,4,0,2,2,4,0,1,4],
  ![0,3,4,3,4,1,1,0,0,4,0,0,1,2,1,4,4,0,4,0,3,4,2,0,4,3,4,0,2,1],
  ![0,0,1,1,1,1,4,3,0,3,0,2,4,4,4,1,1,1,1,1,2,1,3,4,1,4,1,2,3,3],
  ![0,0,0,4,0,4,0,2,0,2,0,3,0,1,0,4,0,4,0,4,0,4,0,1,0,1,0,3,0,2]
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem start : K.col 0 = Pi.single (0 : Fin 30) 1 := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step (j : Fin 29) :
    K.col j.succ = OeisA69191.primeMatrix (ZMod 5) 30 *ᵥ K.col j.castSucc := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverse : K*I=1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> decide +revert

theorem no_opposite_30 :
    ∀ x : ℝ, (OeisA69191.primeMatrix ℝ 30).charpoly.IsRoot x →
      ¬ (OeisA69191.primeMatrix ℝ 30).charpoly.IsRoot (-x) := by
  exact no_opposite_prime_root (0 : Fin 30) rfl
    (det_ne_of_mod_inverse (0 : Fin 30) K I start step inverse)

end OMA.PrimeKrylov.Cert30

/- A kernel-checked modular inverse certificate at order 31. -/

namespace OMA.PrimeKrylov.Cert31

open Matrix

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def K : Matrix (Fin 31) (Fin 31) (ZMod 5) :=
  Matrix.of ![
  ![1,1,1,1,2,3,0,2,3,0,3,4,1,0,2,1,2,0,3,3,3,3,0,4,3,1,1,4,2,1,0],
  ![0,1,1,1,1,1,2,2,4,0,1,3,0,3,2,1,0,4,4,3,0,1,0,3,3,0,3,0,1,1,1],
  ![0,0,0,0,4,4,2,2,2,1,1,2,3,3,3,4,0,4,2,3,0,0,3,3,3,2,1,2,2,1,3],
  ![0,1,1,2,2,4,0,1,4,4,4,0,3,2,1,4,3,3,4,4,4,3,4,0,1,2,4,3,0,1,0],
  ![0,0,4,4,3,3,1,0,3,0,1,1,3,4,4,4,1,1,2,0,1,1,0,3,4,1,4,4,3,4,3],
  ![0,1,1,0,0,0,1,1,2,3,2,0,1,1,3,0,2,2,1,0,3,3,0,1,1,4,2,1,0,0,1],
  ![0,0,2,2,0,0,1,3,4,1,0,4,1,1,1,0,3,0,4,1,4,2,1,2,4,4,1,2,2,0,4],
  ![0,0,0,0,0,3,3,0,0,3,1,4,2,4,4,1,3,4,3,1,2,3,1,0,3,3,4,2,4,0,4],
  ![0,0,0,0,3,3,1,1,3,1,2,1,1,2,0,4,4,3,3,0,0,0,4,0,0,0,4,2,1,0,1],
  ![0,1,1,1,1,1,2,3,0,4,0,0,3,1,0,1,0,3,4,2,3,0,2,4,4,1,0,2,4,0,1],
  ![0,0,0,0,2,2,4,4,4,1,4,0,0,1,1,0,4,0,0,4,0,4,0,2,2,2,4,4,0,0,4],
  ![0,1,1,0,0,3,4,2,3,4,1,4,4,1,2,4,0,1,2,4,0,2,3,2,1,0,3,1,4,1,3],
  ![0,0,2,2,3,3,3,0,2,2,1,0,3,0,0,1,3,4,0,3,1,3,4,4,1,2,3,3,4,2,1],
  ![0,0,0,4,4,4,4,1,0,1,4,1,2,1,4,3,1,1,4,1,1,2,3,1,3,1,2,2,1,3,2],
  ![0,0,0,0,0,0,0,0,4,4,1,1,0,4,0,0,3,0,2,1,2,2,2,0,1,1,1,0,4,1,0],
  ![0,1,1,2,2,4,0,1,4,2,2,0,3,4,1,2,4,2,2,4,4,1,1,3,0,3,3,3,2,3,3],
  ![0,0,4,4,4,4,4,3,2,0,2,1,3,0,0,2,4,4,1,3,0,2,2,1,1,1,3,3,0,0,1],
  ![0,1,1,2,2,0,1,0,3,0,1,0,3,1,4,3,4,4,1,3,3,0,1,1,1,1,4,2,4,0,1],
  ![0,0,1,1,0,0,0,1,2,3,3,2,2,4,4,2,2,0,4,3,4,3,4,2,3,4,0,4,1,4,4],
  ![0,0,0,0,0,0,0,2,2,4,4,1,3,3,4,0,3,3,3,1,4,4,1,0,4,3,1,1,0,3,0],
  ![0,0,4,4,2,2,4,3,0,1,1,3,1,3,1,0,2,0,0,2,2,2,3,2,4,0,2,1,1,3,1],
  ![0,1,1,2,2,4,0,2,0,3,3,3,2,1,0,4,4,1,0,0,4,3,0,2,2,4,4,0,4,0,3],
  ![0,0,3,3,4,4,2,0,3,0,1,4,0,1,1,2,0,0,1,0,1,2,1,3,0,2,4,4,0,0,0],
  ![0,0,0,0,0,4,4,2,2,0,4,1,2,3,1,1,0,3,4,3,2,3,3,4,0,2,0,2,2,4,0],
  ![0,0,2,2,1,1,4,1,4,2,4,2,1,3,0,0,2,1,2,3,3,0,0,3,4,1,4,4,1,0,3],
  ![0,0,0,1,1,1,1,0,1,0,2,0,0,0,4,3,1,3,1,1,0,1,2,2,4,3,1,3,3,4,0],
  ![0,0,4,4,1,1,0,4,0,0,0,2,0,4,4,1,4,2,4,2,1,1,2,3,3,4,3,4,4,1,0],
  ![0,1,1,3,3,4,0,2,1,3,4,4,2,0,4,0,4,4,3,3,2,3,4,0,0,0,4,1,1,3,3],
  ![0,0,4,4,0,0,1,0,4,3,3,0,1,1,1,4,0,0,1,2,2,0,2,0,4,1,2,2,4,0,4],
  ![0,1,1,3,3,1,2,2,1,0,3,3,3,3,2,2,2,4,4,2,2,1,4,3,0,0,1,0,4,0,2],
  ![0,0,2,2,1,1,2,4,3,1,4,0,4,3,1,2,3,1,2,1,0,3,3,4,0,3,2,2,3,4,2]
  ]

private def I : Matrix (Fin 31) (Fin 31) (ZMod 5) :=
  Matrix.of ![
  ![1,0,4,0,1,0,3,0,3,4,3,4,0,4,2,3,1,0,4,0,1,3,0,1,0,2,3,2,1,3,1],
  ![0,4,0,1,4,0,0,2,3,1,4,3,3,0,3,0,3,2,4,3,4,0,2,2,3,0,4,3,0,2,1],
  ![0,4,3,0,2,0,1,0,1,1,1,1,0,4,2,2,4,3,1,0,4,1,1,3,4,2,4,2,3,1,2],
  ![0,3,2,4,0,3,4,1,1,3,3,1,1,2,4,2,4,0,2,3,3,1,1,2,0,4,1,1,1,2,2],
  ![0,2,2,1,1,1,0,1,4,0,4,1,3,1,2,4,1,4,4,1,0,4,3,0,0,4,4,3,0,0,1],
  ![0,4,3,3,3,2,1,3,1,0,0,4,3,1,1,2,0,0,1,2,1,4,0,4,0,1,1,1,2,0,4],
  ![0,4,4,4,3,4,1,2,0,1,3,4,2,2,4,1,3,1,4,0,3,1,3,1,2,3,1,1,3,4,0],
  ![0,4,0,0,0,3,4,1,3,2,3,4,4,4,2,2,2,4,2,3,0,2,1,1,3,0,1,3,3,1,2],
  ![0,4,2,0,2,1,4,1,4,4,2,2,4,4,2,1,0,2,3,1,1,4,3,3,0,1,1,4,0,3,3],
  ![0,2,1,0,3,2,2,3,2,2,0,2,1,2,4,4,0,2,1,2,0,2,0,1,1,0,3,2,1,2,4],
  ![0,2,1,1,1,1,1,1,0,0,1,4,3,0,1,3,0,3,0,4,3,2,4,4,1,3,3,2,2,2,1],
  ![0,4,3,0,4,2,2,1,1,0,0,1,0,3,0,4,2,2,4,2,1,0,4,4,3,1,3,1,3,1,1],
  ![0,1,2,1,3,0,4,3,2,2,4,2,3,0,1,0,1,0,4,2,0,3,3,0,4,1,0,3,1,3,0],
  ![0,1,2,1,3,1,0,2,1,1,1,2,3,4,2,4,4,2,1,3,0,4,0,2,3,3,4,3,4,1,1],
  ![0,2,3,0,3,2,1,2,4,1,1,0,3,2,1,2,1,1,0,0,1,2,0,4,1,4,3,4,4,1,1],
  ![0,0,3,4,0,0,1,0,0,0,2,3,2,4,3,3,3,4,1,3,2,2,4,0,4,1,1,3,3,1,1],
  ![0,1,0,4,4,0,3,4,0,4,3,3,1,0,3,4,0,1,4,2,2,4,4,1,4,2,4,2,4,2,1],
  ![0,4,3,2,3,0,1,2,1,1,2,1,0,3,3,3,4,0,0,2,4,4,0,1,3,0,3,3,3,2,2],
  ![0,1,3,1,3,4,4,0,0,3,3,0,0,0,2,0,4,1,4,4,0,2,2,3,4,4,0,0,4,3,0],
  ![0,4,4,1,2,0,4,4,2,1,2,2,4,3,2,2,4,1,2,0,1,4,2,3,4,2,4,1,0,4,2],
  ![0,2,1,2,1,2,1,1,3,4,2,0,1,3,4,1,2,1,4,4,4,4,0,1,4,4,3,3,4,1,4],
  ![0,3,3,2,2,0,4,2,1,2,3,4,1,2,4,3,0,1,2,3,1,3,0,1,1,3,1,1,2,1,1],
  ![0,1,2,4,1,1,2,0,3,0,0,1,1,0,4,0,3,3,0,3,3,0,2,0,0,0,0,0,2,0,1],
  ![0,3,3,1,1,3,1,4,1,2,2,1,1,4,1,3,3,4,0,0,3,0,4,2,0,4,2,1,0,2,4],
  ![0,2,3,3,0,1,0,2,1,3,1,0,2,1,1,3,3,3,3,2,4,1,1,0,4,4,2,3,3,1,2],
  ![0,0,4,0,4,0,1,4,3,0,3,1,0,4,4,1,0,3,2,4,1,2,3,0,1,3,3,2,0,1,4],
  ![0,2,1,2,0,3,1,3,4,4,3,1,2,4,2,4,1,1,4,2,2,2,4,2,2,2,4,1,3,0,2],
  ![0,3,1,3,2,2,4,2,0,1,2,4,1,1,1,1,0,4,2,3,4,3,3,3,1,3,2,4,0,0,0],
  ![0,2,4,3,3,1,1,1,0,3,3,1,4,0,4,4,0,1,3,1,1,3,2,0,4,2,3,0,0,2,0],
  ![0,3,0,2,4,4,2,4,2,2,1,4,2,0,1,1,1,4,1,4,3,2,2,0,3,3,2,0,3,3,1],
  ![0,0,0,0,1,0,3,0,3,0,4,0,3,0,4,0,4,0,4,0,2,0,3,0,2,0,3,0,2,0,4]
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem start : K.col 0 = Pi.single (0 : Fin 31) 1 := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step (j : Fin 30) :
    K.col j.succ = OeisA69191.primeMatrix (ZMod 5) 31 *ᵥ K.col j.castSucc := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverse : K*I=1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> decide +revert

theorem no_opposite_31 :
    ∀ x : ℝ, (OeisA69191.primeMatrix ℝ 31).charpoly.IsRoot x →
      ¬ (OeisA69191.primeMatrix ℝ 31).charpoly.IsRoot (-x) := by
  exact no_opposite_prime_root (0 : Fin 31) rfl
    (det_ne_of_mod_inverse (0 : Fin 31) K I start step inverse)

end OMA.PrimeKrylov.Cert31

/- A kernel-checked modular inverse certificate at order 32. -/

namespace OMA.PrimeKrylov.Cert32

open Matrix

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def K : Matrix (Fin 32) (Fin 32) (ZMod 5) :=
  Matrix.of ![
  ![1,1,1,1,2,3,1,4,3,3,4,0,2,0,2,1,2,2,4,3,2,1,2,3,4,2,4,4,1,0,1,4],
  ![0,1,1,1,1,3,4,3,1,2,3,2,2,3,0,4,1,2,4,3,3,4,4,0,0,0,3,3,1,0,4,4],
  ![0,0,0,0,4,4,0,0,0,4,0,3,4,3,2,2,4,2,1,4,2,1,0,0,2,0,4,2,2,0,3,0],
  ![0,1,1,2,2,2,3,0,4,0,2,2,3,2,0,2,3,0,0,2,1,2,0,0,3,4,4,4,3,1,3,3],
  ![0,0,4,4,4,4,2,1,1,3,0,4,2,1,3,1,3,3,2,1,1,3,2,1,2,1,4,3,1,0,1,2],
  ![0,1,1,0,0,2,3,0,2,1,4,3,2,0,4,4,1,0,2,4,1,0,4,4,1,1,2,1,2,0,3,1],
  ![0,0,2,2,0,0,2,4,4,3,4,3,0,3,3,4,4,0,4,4,2,2,1,2,3,3,0,3,0,1,0,3],
  ![0,0,0,0,0,4,4,1,1,0,4,2,1,4,0,1,4,1,3,0,0,0,1,2,4,3,4,4,3,4,4,3],
  ![0,0,0,0,4,4,2,2,0,4,2,2,1,4,3,2,1,0,2,4,0,4,4,3,1,4,3,1,2,1,4,2],
  ![0,1,1,1,1,4,0,3,1,4,1,3,0,3,3,0,2,0,2,0,4,4,4,0,0,2,4,0,3,2,3,4],
  ![0,0,0,0,3,3,4,4,1,4,3,3,1,3,0,4,0,1,1,1,1,0,4,0,3,2,1,2,4,2,1,2],
  ![0,1,1,0,0,1,2,2,4,2,4,2,1,4,2,0,0,1,0,4,4,0,3,1,2,0,0,3,4,1,3,2],
  ![0,0,2,2,3,3,3,0,0,2,4,0,0,4,2,1,3,3,0,1,3,2,0,2,1,4,1,1,2,1,1,4],
  ![0,0,0,4,4,4,4,1,0,3,0,2,0,3,2,4,2,2,4,0,3,2,1,4,3,3,3,3,1,3,0,2],
  ![0,0,0,0,1,1,2,2,0,1,0,4,4,4,4,1,0,0,4,0,2,1,1,1,1,1,0,1,1,1,1,1],
  ![0,1,1,2,2,2,3,2,1,0,2,3,1,0,2,0,4,4,4,0,1,0,0,0,4,1,1,3,1,1,2,2],
  ![0,0,4,4,4,4,4,3,1,3,3,4,0,3,3,1,4,3,0,0,0,0,2,0,0,1,1,4,3,1,2,3],
  ![0,1,1,2,2,3,4,0,4,0,3,0,3,2,1,1,0,1,3,3,1,2,2,4,3,0,3,0,4,2,1,1],
  ![0,0,1,1,0,0,4,0,0,2,4,4,2,0,2,1,1,3,4,1,4,0,3,1,3,2,1,1,2,3,3,4],
  ![0,0,0,0,0,4,4,2,2,2,1,4,4,3,3,4,4,4,1,2,1,0,3,1,3,1,4,3,1,1,0,2],
  ![0,0,4,4,3,3,3,2,4,0,3,1,3,1,3,1,2,1,0,3,1,0,4,0,4,1,0,0,4,2,3,2],
  ![0,1,1,2,2,2,3,2,1,3,0,2,0,1,1,3,2,0,2,4,4,0,1,4,2,0,2,3,4,2,1,4],
  ![0,0,3,3,4,4,1,4,4,4,0,2,1,1,0,2,4,4,2,2,2,3,4,1,4,0,0,1,2,0,3,1],
  ![0,0,0,0,0,1,1,3,3,0,1,4,4,3,0,4,1,1,3,0,4,3,4,0,0,4,1,4,1,3,4,2],
  ![0,0,2,2,1,1,3,0,1,1,1,3,1,4,1,4,1,0,2,2,3,4,1,2,2,2,2,4,2,2,4,2],
  ![0,0,0,1,1,1,1,3,4,4,2,2,3,2,3,3,2,2,0,4,1,1,0,1,1,4,2,4,3,4,0,2],
  ![0,0,4,4,2,2,3,2,2,2,3,4,3,3,3,2,4,0,1,2,4,0,3,4,2,1,4,1,4,4,1,0],
  ![0,1,1,3,3,1,2,0,0,0,3,4,4,2,4,1,0,1,1,1,2,2,2,4,2,1,2,3,4,2,4,0],
  ![0,0,4,4,1,1,2,1,0,4,4,2,3,3,1,1,2,2,3,0,1,4,3,3,1,0,2,3,3,3,2,3],
  ![0,1,1,3,3,3,4,2,2,4,4,1,2,0,2,1,2,3,1,3,3,2,1,4,1,3,4,2,3,0,4,3],
  ![0,0,2,2,1,1,0,2,1,1,4,3,3,0,0,3,4,1,4,2,1,4,3,0,2,2,3,0,0,1,3,0],
  ![0,0,0,1,1,3,3,3,4,3,3,0,0,2,4,2,2,2,2,3,1,0,2,1,2,4,0,4,1,4,3,3]
  ]

private def I : Matrix (Fin 32) (Fin 32) (ZMod 5) :=
  Matrix.of ![
  ![1,2,0,0,3,4,2,1,3,1,1,4,4,4,2,2,1,2,2,3,2,3,4,0,3,2,3,0,3,1,0,1],
  ![0,4,1,3,1,2,1,0,0,0,0,0,2,3,3,1,2,4,4,4,0,0,2,2,2,2,2,3,2,4,3,1],
  ![0,1,2,4,0,4,0,0,3,0,2,4,2,1,0,4,4,2,3,3,1,3,2,0,2,2,1,1,2,2,1,2],
  ![0,4,4,2,2,0,1,3,0,4,3,1,4,3,2,2,2,3,2,4,4,2,2,4,4,3,2,2,1,0,0,4],
  ![0,3,0,1,1,1,3,3,2,0,0,3,3,4,1,0,3,1,4,1,0,4,4,4,3,3,1,4,2,3,4,0],
  ![0,2,1,2,1,2,2,1,0,0,2,3,2,1,1,1,1,2,3,4,1,1,4,4,2,2,0,2,4,0,0,4],
  ![0,4,2,0,4,0,2,2,1,3,1,3,2,1,0,1,2,1,0,0,1,0,1,4,2,3,3,2,0,1,0,3],
  ![0,3,4,3,3,4,2,1,1,4,2,2,4,4,3,3,3,4,0,1,4,4,3,1,1,1,0,2,1,1,4,4],
  ![0,0,4,0,0,0,3,1,0,4,4,0,1,2,0,4,4,1,1,0,4,0,4,4,0,2,4,1,1,0,1,3],
  ![0,2,2,2,3,2,3,3,0,0,0,1,2,1,1,1,0,0,1,1,0,0,2,4,0,0,1,4,3,3,0,2],
  ![0,4,1,0,2,4,0,4,2,0,0,2,3,0,2,3,0,1,1,4,0,0,4,3,2,2,1,0,1,1,3,3],
  ![0,3,1,0,0,4,4,3,0,4,3,2,1,3,2,3,3,4,4,2,3,4,2,2,0,3,3,0,0,1,2,3],
  ![0,2,4,1,4,1,3,4,4,3,0,4,4,4,3,1,3,0,0,0,4,1,4,3,0,4,2,2,3,0,0,3],
  ![0,4,0,1,3,4,0,3,0,0,2,0,3,0,1,4,0,0,4,3,2,0,1,3,1,3,2,1,4,1,3,2],
  ![0,4,4,0,2,2,1,3,2,0,3,4,1,2,1,0,4,3,0,1,3,4,2,0,0,2,2,3,0,0,3,3],
  ![0,1,0,3,2,1,2,4,3,4,1,2,3,0,1,2,3,3,2,0,2,0,1,4,4,1,0,4,1,0,0,1],
  ![0,2,4,2,1,0,0,4,1,4,1,4,4,1,0,1,1,1,0,0,4,1,4,0,4,1,0,0,4,0,1,4],
  ![0,3,2,0,0,3,4,3,3,4,3,0,1,4,1,2,1,1,4,2,0,0,2,2,3,3,4,3,3,4,1,2],
  ![0,1,4,3,0,2,4,4,4,0,0,1,2,3,0,3,2,0,3,1,4,3,0,1,0,1,3,1,1,1,0,2],
  ![0,3,2,2,2,2,4,0,2,3,0,3,0,4,1,3,3,0,3,0,0,2,2,0,2,1,4,3,4,4,1,2],
  ![0,0,0,3,3,4,4,0,1,1,4,1,4,1,3,2,1,1,3,3,4,0,4,1,1,1,1,1,1,2,1,3],
  ![0,3,0,3,1,0,1,2,1,2,2,3,2,0,2,4,1,3,4,1,0,4,3,4,4,1,4,4,2,4,3,2],
  ![0,2,4,1,2,3,1,2,0,0,2,2,3,4,0,2,0,4,4,1,1,4,0,0,1,0,0,3,0,4,2,4],
  ![0,2,2,0,0,2,3,2,0,2,0,1,2,0,4,2,0,1,3,0,2,4,4,0,1,0,1,1,1,0,1,4],
  ![0,2,4,0,4,2,4,3,2,4,4,4,1,0,0,1,3,2,1,3,4,3,1,1,3,0,0,4,4,3,0,1],
  ![0,2,3,4,0,1,2,0,1,4,3,4,3,4,1,4,4,4,3,2,3,2,4,4,0,0,2,4,2,1,3,0],
  ![0,0,1,3,0,3,4,1,0,3,0,3,3,0,2,1,2,4,4,0,3,3,0,4,2,2,3,3,3,2,2,3],
  ![0,1,3,2,4,3,0,1,0,0,3,1,1,1,3,2,1,0,0,1,4,2,2,2,0,1,1,2,0,2,1,0],
  ![0,2,2,4,1,1,0,4,0,2,2,0,4,2,2,4,4,3,0,3,1,0,3,3,0,4,4,3,0,1,4,0],
  ![0,3,4,1,0,4,1,1,1,3,3,0,1,3,3,1,1,2,2,2,1,0,4,2,2,1,0,2,0,4,0,0],
  ![0,1,1,0,0,1,4,2,4,3,2,4,4,1,2,3,4,4,3,1,4,0,1,1,3,3,0,0,0,4,0,3],
  ![0,4,0,0,0,4,0,3,0,2,0,1,0,4,0,2,0,1,0,4,0,0,0,4,0,2,0,0,0,1,0,2]
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem start : K.col 0 = Pi.single (0 : Fin 32) 1 := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step (j : Fin 31) :
    K.col j.succ = OeisA69191.primeMatrix (ZMod 5) 32 *ᵥ K.col j.castSucc := by
  funext i
  decide +revert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverse : K*I=1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> decide +revert

theorem no_opposite_32 :
    ∀ x : ℝ, (OeisA69191.primeMatrix ℝ 32).charpoly.IsRoot x →
      ¬ (OeisA69191.primeMatrix ℝ 32).charpoly.IsRoot (-x) := by
  exact no_opposite_prime_root (0 : Fin 32) rfl
    (det_ne_of_mod_inverse (0 : Fin 32) K I start step inverse)

end OMA.PrimeKrylov.Cert32

namespace OMA.PrimeKrylov

open Matrix Polynomial

/-- The literal strict ordering in the conjecture holds at all nine checked orders. -/
theorem spectral_24_to_32 (n : ℕ) (lower : 24 ≤ n) (upper : n ≤ 32) :
    ∃ ev : Fin n → ℝ,
      (OeisA69191.primeMatrix ℝ n).charpoly = ∏ i : Fin n, (X - C (ev i)) ∧
      StrictAnti (fun i : Fin n => (-1:ℝ)^i.val * ev i) ∧
      ∀ i : Fin n, 0 < (-1:ℝ)^i.val * ev i := by
  apply Interlacing.spectral_of_no_opposite rank_one_interlace n (by omega)
  interval_cases n
  · exact Cert24.no_opposite_24
  · exact Cert25.no_opposite_25
  · exact Cert26.no_opposite_26
  · exact Cert27.no_opposite_27
  · exact Cert28.no_opposite_28
  · exact Cert29.no_opposite_29
  · exact Cert30.no_opposite_30
  · exact Cert31.no_opposite_31
  · exact Cert32.no_opposite_32


/-- A uniform supply of finite-field inverse certificates would give the
original conjecture. The checker only needs one prime modulus per size. -/
theorem spectral_of_uniform_modular_certificates
    (certificate : ∀ n : ℕ, 24 ≤ n+1 →
      ∃ (p : ℕ) (_hp : p.Prime) (K J : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p)),
        K.col 0 = Pi.single (0 : Fin (n+1)) 1 ∧
        (∀ j : Fin n, K.col j.succ =
          OeisA69191.primeMatrix (ZMod p) (n+1) *ᵥ K.col j.castSucc) ∧ K*J=1) :
    type_of% @OeisA69191.conjecture_2 := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+1 := ⟨n-1,by omega⟩
  obtain ⟨p,hp,K,J,start,step,inv⟩ := certificate m hn
  let : Fact p.Prime := ⟨hp⟩
  apply Interlacing.spectral_of_no_opposite rank_one_interlace (m+1) (by omega)
  exact no_opposite_prime_root 0 rfl (det_ne_of_mod_inverse 0 K J start step inv)

/-- The irreducibility conjecture implies the strict spectral conjecture. -/
theorem spectral_of_rational_irreducibility
    (hirr : type_of% @OeisA69191.conjecture_1) :
    type_of% @OeisA69191.conjecture_2 := by
  intro n hn
  let k : Fin n := ⟨0,by omega⟩
  apply Interlacing.spectral_of_no_opposite rank_one_interlace n (by omega)
  exact no_opposite_of_rational_irreducible k rfl (hirr n hn)

end OMA.PrimeKrylov

#print axioms OMA.PrimeKrylov.not_spectral_at_23
#print axioms OMA.PrimeKrylov.spectral_24_to_32
#print axioms OMA.PrimeKrylov.spectral_of_uniform_modular_certificates
#print axioms OMA.PrimeKrylov.spectral_of_rational_irreducibility
