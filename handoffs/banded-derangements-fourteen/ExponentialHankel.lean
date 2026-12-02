import Mathlib

/-! Hankel certificates for finite sums of distinct nonzero exponential modes. -/

namespace OMA.ExponentialHankel

open Matrix
open scoped BigOperators

variable {K : Type*} [Field K]

def exponentialSum {d : ℕ} (coefficient mode : Fin d → K) (n : ℕ) : K :=
  ∑ i, coefficient i * mode i ^ n

def hankel (f : ℕ → K) (d offset : ℕ) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j => f (offset+i.val+j.val)

theorem hankel_factor {d : ℕ} (coefficient mode : Fin d → K) (offset : ℕ) :
    hankel (exponentialSum coefficient mode) d offset =
      (vandermonde mode)ᵀ * diagonal (fun i => coefficient i * mode i ^ offset) *
        vandermonde mode := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [hankel,exponentialSum,Matrix.of_apply,Matrix.mul_diagonal,
    Matrix.transpose_apply,Matrix.vandermonde_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_add,pow_add]
  ring

theorem det_hankel_ne_zero {d : ℕ} (coefficient mode : Fin d → K)
    (hmode : Function.Injective mode) (h0 : ∀ i, mode i ≠ 0)
    (hcoeff : ∀ i, coefficient i ≠ 0) (offset : ℕ) :
    (hankel (exponentialSum coefficient mode) d offset).det ≠ 0 := by
  rw [hankel_factor,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal]
  have hv : (vandermonde mode).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hmode
  refine mul_ne_zero (mul_ne_zero hv ?_) hv
  exact Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hcoeff i) (pow_ne_zero _ (h0 i))

/-- A nonzero d-by-d Hankel determinant rules out every smaller recurrence
that already holds at the rows used to form that matrix. -/
theorem order_ge_of_hankel {f : ℕ → K} {d r offset : ℕ} (rec : Fin r → K)
    (hdet : (hankel f d offset).det ≠ 0)
    (hrec : ∀ i : Fin d, f (offset+i.val+r) = ∑ j : Fin r, rec j * f (offset+i.val+j.val)) :
    d ≤ r := by
  by_contra! hrd
  let k : Fin d := ⟨r,hrd⟩
  let inj (j : Fin r) : Fin d := ⟨j.val,j.isLt.trans hrd⟩
  let v (i : Fin d) : K :=
    (if i=k then 1 else 0) - ∑ j : Fin r, if i=inj j then rec j else 0
  have hvk : v k=1 := by
    have H (j : Fin r) : k ≠ inj j := by
      intro h
      have hh := congrArg Fin.val h
      exact (ne_of_gt j.isLt) hh
    simp [v,H]
  have hv0 : v ≠ 0 := by
    intro he
    have H : v k=0 := congrFun he k
    exact one_ne_zero (hvk.symm.trans H)
  have he : (hankel f d offset).mulVec v = 0 := by
    funext i
    change (∑ j : Fin d, f (offset+i.val+j.val)*v j)=0
    simp only [v,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,
      Finset.mul_sum]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
      (f:=fun a : Fin d => fun b : Fin r =>
        if a=inj b then f (offset+i.val+a.val)*rec b else 0)]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,k,inj]
    rw [hrec i]
    simp only [mul_comm,sub_self]
  exact hv0 (Matrix.eq_zero_of_mulVec_eq_zero hdet he)

/-- Distinct nonzero modes with nonzero coefficients have no shorter
constant-coefficient recurrence over the field, even with arbitrary start. -/
theorem eventual_recurrence_order_ge_modes {d r offset : ℕ}
    (coefficient mode : Fin d → K) (rec : Fin r → K)
    (hmode : Function.Injective mode) (h0 : ∀ i, mode i ≠ 0)
    (hcoeff : ∀ i, coefficient i ≠ 0)
    (hrec : ∀ n ≥ offset,
      exponentialSum coefficient mode (n+r) =
        ∑ j : Fin r, rec j * exponentialSum coefficient mode (n+j.val)) :
    d ≤ r := by
  refine order_ge_of_hankel rec (det_hankel_ne_zero coefficient mode hmode h0 hcoeff offset) ?_
  intro i
  exact hrec (offset+i.val) (by omega)

/-- With nonzero constant coefficient, an annihilator propagates a zero tail backward. -/
theorem zero_of_eventually_zero_of_annihilator {f : ℕ → K} {e : ℕ}
    (c : Fin (e+1) → K) (h0 : c 0 ≠ 0)
    (annihilates : ∀ n : ℕ, ∑ i : Fin (e+1), c i * f (n+i.val) = 0)
    (offset : ℕ) (tail : ∀ n ≥ offset, f n = 0) : ∀ n, f n = 0 := by
  induction offset with
  | zero => intro n; exact tail n (Nat.zero_le n)
  | succ offset ih =>
    apply ih
    intro n hn
    by_cases h : offset+1 ≤ n
    · exact tail n h
    have hn' : n=offset := by omega
    subst n
    have eq := annihilates offset
    rw [Fin.sum_univ_succ] at eq
    have rest : (∑ i : Fin e, c i.succ * f (offset+i.succ.val)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [tail _ (by simp only [Fin.val_succ]; omega),mul_zero]
    rw [rest,add_zero,Fin.val_zero,add_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left h0

theorem recurrence_of_eventual_of_annihilator {f : ℕ → K} {e r : ℕ}
    (c : Fin (e+1) → K) (h0 : c 0 ≠ 0)
    (annihilates : ∀ n : ℕ, ∑ i : Fin (e+1), c i * f (n+i.val) = 0)
    (b : Fin r → K) (offset : ℕ)
    (eventual : ∀ n ≥ offset, f (n+r) = ∑ j : Fin r, b j * f (n+j.val)) :
    ∀ n, f (n+r) = ∑ j : Fin r, b j * f (n+j.val) := by
  let g (n : ℕ) := f (n+r) - ∑ j : Fin r, b j * f (n+j.val)
  have hg (n : ℕ) : ∑ i : Fin (e+1), c i * g (n+i.val) = 0 := by
    simp only [g,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    have hfirst : ∑ i : Fin (e+1), c i * f (n+i.val+r) = 0 := by
      simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using annihilates (n+r)
    rw [hfirst,Finset.sum_comm]
    have hlast (j : Fin r) : (∑ i : Fin (e+1), c i * (b j * f (n+i.val+j.val))) = 0 := by
      calc
        _ = b j * (∑ i : Fin (e+1), c i * f ((n+j.val)+i.val)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [show n+i.val+j.val = n+j.val+i.val by omega]
          ring
        _ = 0 := by rw [annihilates,mul_zero]
    simp only [hlast,Finset.sum_const_zero,sub_zero]
  have hTail : ∀ n ≥ offset, g n = 0 := fun n hn => sub_eq_zero.mpr (eventual n hn)
  intro n
  exact sub_eq_zero.mp (zero_of_eventually_zero_of_annihilator c h0 hg offset hTail n)

/-- A fixed nonzero Hankel minor certifies eventual order when an
annihilator has nonzero constant coefficient. -/
theorem eventual_order_ge_of_hankel_and_annihilator {f : ℕ → K} {e d r start offset : ℕ}
    (c : Fin (e+1) → K) (h0 : c 0 ≠ 0)
    (annihilates : ∀ n : ℕ, ∑ i : Fin (e+1), c i * f (n+i.val) = 0)
    (b : Fin r → K) (hdet : (hankel f d start).det ≠ 0)
    (eventual : ∀ n ≥ offset, f (n+r) = ∑ j : Fin r, b j * f (n+j.val)) : d ≤ r := by
  refine order_ge_of_hankel b hdet ?_
  intro i
  exact recurrence_of_eventual_of_annihilator c h0 annihilates b offset eventual (start+i.val)

end OMA.ExponentialHankel

#print axioms OMA.ExponentialHankel.det_hankel_ne_zero
#print axioms OMA.ExponentialHankel.order_ge_of_hankel
#print axioms OMA.ExponentialHankel.eventual_recurrence_order_ge_modes

#print axioms OMA.ExponentialHankel.eventual_order_ge_of_hankel_and_annihilator
