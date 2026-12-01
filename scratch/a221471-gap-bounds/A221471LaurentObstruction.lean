import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

/-! The algebraic obstruction at the end of the square Lucas gap argument. -/

namespace OMA.A221471.LaurentObstruction

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

noncomputable def rayPolynomial (B : K) (n : ℕ) : K[X] :=
  C B * X^n * (X-C 1) + (X+C 1)

noncomputable def slope (n : ℕ) : K[X] :=
  C ((n:K)+1)*X - C (n:K)

noncomputable def residual (n : ℕ) : K[X] :=
  C (n:K)*X^2 + (C 2*X - C (n:K))

omit [CharZero K] in
theorem differential_identity (B : K) {n : ℕ} (hn : 0<n) :
    X*(X-C 1)*(rayPolynomial B n).derivative - slope n * rayPolynomial B n =
      -(residual n : K[X]) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have dh : (rayPolynomial B (k+1)).derivative =
      C B*(C ((k:K)+1)*X^k)*(X-C 1)+C B*X^(k+1)+1 := by
    simp [rayPolynomial,derivative_mul]
  have htwo : C (2:K)=(2:K[X]) := by
    calc
      C (2:K) = C (1+1:K) := by norm_num
      _ = 1+1 := by rw [map_add,C_1]
      _ = 2 := by norm_num
  rw [dh]
  simp [rayPolynomial,slope,residual,pow_succ,map_add,htwo]
  ring

omit [CharZero K] in
private theorem ray_degree {B : K} (hB : B≠0) {n : ℕ} (hn : 0<n) :
    (rayPolynomial B n).natDegree=n+1 := by
  have hd : (C B * X^n * (X-C 1)).natDegree = n+1 := by
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hB) (pow_ne_zero _ X_ne_zero))
      (X_sub_C_ne_zero _),natDegree_C_mul hB,natDegree_X_pow,natDegree_X_sub_C]
  unfold rayPolynomial
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact hd
  · rw [natDegree_X_add_C,hd]
    omega

private theorem residual_degree {n : ℕ} (hn : 0<n) :
    (residual n : K[X]).natDegree=2 := by
  have hm : (n:K)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have hhead : (C (n:K)*X^2).natDegree=2 := by
    rw [natDegree_C_mul hm,natDegree_X_pow]
  unfold residual
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact hhead
  · rw [hhead]
    have h₁ : (C (2:K)*X).natDegree=1 := by
      rw [natDegree_C_mul (by norm_num : (2:K)≠0),natDegree_X]
    have h₂ := natDegree_sub_le (C (2:K)*X) (C (n:K))
    rw [h₁,natDegree_C] at h₂
    omega

/-- On substituting a nonzero multiple of X², the ray polynomial of
degree at least six cannot be a nonzero scalar times an ordinary square. -/
theorem ray_comp_not_square {a B c : K} (ha : a≠0) (hB : B≠0) (hc : c≠0)
    {n : ℕ} (hn : 5≤n) (q : K[X]) :
    C c * q^2 ≠ (rayPolynomial B n).comp (C a * X^2) := by
  intro he
  let f : K[X] := C a*X^2
  let p := rayPolynomial B n
  let r : K[X] := residual n
  have fdeg : f.natDegree=2 := by
    unfold f
    rw [natDegree_C_mul ha,natDegree_X_pow]
  have pdeg : p.natDegree=n+1 := ray_degree hB (by omega)
  have rdeg : r.natDegree=2 := residual_degree (by omega)
  change C c * q^2 = p.comp f at he
  have qdeg := congrArg natDegree he
  rw [natDegree_C_mul hc,natDegree_pow,natDegree_comp,pdeg,fdeg] at qdeg
  have hd : q ∣ p.comp f := by
    refine ⟨C c*q,?_⟩
    rw [← he,pow_two]
    ring
  have hder : q ∣ derivative (p.comp f) := by
    rw [← he,derivative_mul,derivative_C,zero_mul,zero_add,derivative_sq]
    exact ⟨C c*C 2*derivative q,by ring⟩
  have hoid := congrArg (fun g : K[X] => g.comp f * f.derivative)
    (differential_identity B (by omega : 0<n))
  change ((X*(X-C 1)*p.derivative - slope n*p).comp f) * f.derivative =
    (-r).comp f * f.derivative at hoid
  simp only [sub_comp,mul_comp,neg_comp] at hoid
  have hEq : (X*(X-C 1) : K[X]).comp f * (p.comp f).derivative -
      ((slope n : K[X]).comp f * f.derivative) * p.comp f =
        -(r.comp f) * f.derivative := by
    rw [← hoid,derivative_comp,mul_comp,sub_comp]
    ring
  have hdiv : q ∣ -(r.comp f) * f.derivative := by
    rw [← hEq]
    exact dvd_sub (dvd_mul_of_dvd_right hder _) (dvd_mul_of_dvd_right hd _)
  have hfder : f.derivative≠0 := by
    simp [f,derivative_mul,ha]
  have hComp : (r.comp f).natDegree=4 := by rw [natDegree_comp,rdeg,fdeg]
  have hrcomp : r.comp f≠0 := by
    intro hz
    rw [hz,natDegree_zero] at hComp
    omega
  have hle := natDegree_le_of_dvd hdiv (mul_ne_zero (neg_ne_zero.mpr hrcomp) hfder)
  have hdeg := natDegree_mul_le (p:=-(r.comp f)) (q:=f.derivative)
  have hf' := natDegree_derivative_le (p:=f)
  rw [natDegree_neg,hComp] at hdeg
  rw [fdeg] at hf'
  omega

#print axioms differential_identity
#print axioms ray_comp_not_square


/-- The same obstruction holds for Laurent squares. Clearing the
denominator of a Laurent square of a polynomial also clears that of
its square root, by comparing the first nonzero coefficient. -/
theorem ray_comp_not_laurent_square {a B c : K} (ha : a≠0) (hB : B≠0) (hc : c≠0)
    {n : ℕ} (hn : 5≤n) (g : LaurentPolynomial K) :
    LaurentPolynomial.C c * g^2 ≠ ((rayPolynomial B n).comp (C a * X^2)).toLaurent := by
  intro hg
  let P := (rayPolynomial B n).comp (C a * X^2)
  change LaurentPolynomial.C c * g^2 = P.toLaurent at hg
  obtain ⟨k,p,hp⟩ := LaurentPolynomial.exists_T_pow g
  have he : C c * p^2 = P * X^(2*k) := by
    apply toLaurent_injective
    simp only [map_mul,map_pow,toLaurent_C,hp,toLaurent_X,← hg,mul_pow,
      LaurentPolynomial.T_pow,Nat.cast_mul,Nat.cast_ofNat,mul_one]
    ring
  have hd : P.natDegree = (n+1)*2 := by
    simp only [P,natDegree_comp,ray_degree hB (by omega : 0<n),natDegree_C_mul ha,natDegree_X_pow]
  have hP : P≠0 := by
    intro hz
    rw [hz,natDegree_zero] at hd
    omega
  have hX (k : ℕ) : (X:K[X])^k≠0 := pow_ne_zero k X_ne_zero
  have hp0 : p≠0 := by
    intro hz
    rw [hz,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at he
    exact (mul_ne_zero hP (hX _)) he.symm
  have ht := congrArg natTrailingDegree he
  rw [pow_two,natTrailingDegree_mul (C_ne_zero.mpr hc) (mul_ne_zero hp0 hp0),
    natTrailingDegree_C,natTrailingDegree_mul hp0 hp0,natTrailingDegree_mul hP (hX _),
    natTrailingDegree_X_pow] at ht
  have hdiv : X^k ∣ p := by
    rw [X_pow_dvd_iff]
    intro j hj
    exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  obtain ⟨q,hq⟩ := hdiv
  have hpow : (X:K[X])^(2*k)=(X^k)^2 := by rw [← pow_mul,mul_comm 2 k]
  have heq : C c * q^2 = P := by
    apply mul_right_cancel₀ (hX (2*k))
    calc
      (C c*q^2)*X^(2*k)=C c*p^2 := by rw [hpow,hq]; ring
      _ = P*X^(2*k) := he
  exact ray_comp_not_square ha hB hc hn q heq

#print axioms ray_comp_not_laurent_square

end OMA.A221471.LaurentObstruction

