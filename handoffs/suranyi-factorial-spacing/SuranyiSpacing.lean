import Mathlib
noncomputable section
namespace SuranyiSpacing
open Finset
def block (B d : ℕ) := ∏ j ∈ range d, (B+1+j)
theorem block_factorial {A B d : ℕ} (h : (B+d).factorial=A.factorial*B.factorial) : block B d=A.factorial := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos B)
  calc B.factorial * block B d = (B+d).factorial := by simpa [block,Nat.ascFactorial_eq_prod_range] using Nat.factorial_mul_ascFactorial B d
       _ = B.factorial * A.factorial := h.trans (Nat.mul_comm _ _)
theorem nearby_multiples {q x y d : ℕ} (hx:q∣x) (hy:q∣y) (lt:d<q)
    (close1:x≤y+d) (close2:y≤x+d) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · have := Nat.le_of_dvd (show 0<y-x by omega) (Nat.dvd_sub hy hx)
    omega
  · exact h
  · have := Nat.le_of_dvd (show 0<x-y by omega) (Nat.dvd_sub hx hy)
    omega
theorem binary_error (A : ℕ) : A≤A.factorial.factorization 2+Nat.log 2 A+1 ∧ A.factorial.factorization 2≤A := by
  have digit := sub_one_mul_padicValNat_factorial (p:=2) A
  rw [show 2-1=1 by decide,Nat.one_mul,←Nat.factorization_def _ Nat.prime_two] at digit
  by_cases az : A=0
  · simp [az]
  have sum := List.sum_le_card_nsmul (Nat.digits 2 A) 1 (fun _ hx=>by have:=Nat.digits_lt_base (by decide : 1<2) hx;omega)
  have small : (Nat.digits 2 A).sum ≤ (Nat.digits 2 A).length := by simpa using sum
  rw [Nat.length_digits 2 A (by decide) az] at small
  omega
/-- The maximal dyadic valuation in a product of d consecutive integers accounts
for all but at most d*K of the binary prime valuation whenever d<2^K. -/
theorem binary_anchor (A B d K : ℕ) (hd : 0<d) (short : d<2^K) (eq : block B d=A.factorial) :
    ∃ j<d, let v:=(B+1+j).factorization 2
           v≤A ∧ A≤v+d*K+Nat.log 2 A+1 := by
  classical
  let val:=fun j=>(B+1+j).factorization 2
  obtain ⟨j,hj,hmax⟩:=Finset.exists_max_image (range d) val ⟨0,mem_range.mpr hd⟩
  have total : ∑ i ∈ range d, val i = A.factorial.factorization 2 := by
    rw [←eq];exact (Nat.factorization_prod_apply (fun x _ => by omega : ∀ x∈range d, B+1+x≠0)).symm
  have errorBound : ∀ i∈(range d).erase j,val i≤K := by
    intro i hi
    have ne:= (mem_erase.mp hi).1
    have di:=mem_range.mp (mem_erase.mp hi).2
    have dj:=mem_range.mp hj
    by_contra! hbig
    have mk (z : ℕ) (hz:K≤val z) : 2^K∣B+1+z := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hz
    have same:=nearby_multiples (mk i hbig.le) (mk j (hbig.le.trans (hmax _ (mem_erase.mp hi).2))) short (by omega) (by omega)
    omega
  have bound : ∑ i ∈ (range d).erase j, val i ≤ d*K := by
    calc _ ≤ ∑ _ ∈ (range d).erase j, K := sum_le_sum errorBound
         _ ≤ d*K := by simp;exact Nat.mul_le_mul_right _ (by have:=card_erase_lt_of_mem hj;simpa using this.le)
  have joined:=sum_erase_add (range d) val hj
  rw [total] at joined
  have bounds:=binary_error A
  refine ⟨j,mem_range.mp hj,?_⟩
  change val j ≤ A ∧ A≤val j+ d*K+Nat.log 2 A+1
  omega
#print axioms binary_anchor
end SuranyiSpacing

namespace SuranyiSpacing
open Finset
theorem factorial_ratio {a b F E : ℕ} (fp:0<F) (bF:b≤F) (dist:b≤a+E) :
    b.factorial≤a.factorial*F^E := by
  by_cases ba : b≤a
  · exact (Nat.factorial_le ba).trans (Nat.le_mul_of_pos_right _ (pow_pos fp _))
  have eq:b=a+(b-a):=by omega
  calc b.factorial = a.factorial*(a+1).ascFactorial (b-a) := by
         rw [Nat.factorial_mul_ascFactorial,←eq]
       _ ≤ a.factorial*F^E := by
         apply Nat.mul_le_mul_left
         exact (Nat.ascFactorial_le_pow_add a (b-a)).trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right fp (by omega)))

theorem narrow_powers {L U W : ℕ} (lo:L≤U) (near:2*W*(U-L)<U) (d : ℕ) (dw:d≤W) :
    U^d < 2*L^d := by
  have up : 0<U:=by omega
  let z:ℝ:=(U-L:ℕ)/ (U:ℝ)
  have UR : (0:ℝ)<U:=by exact_mod_cast up
  have zz : 0≤z := by dsimp [z];positivity
  have z1 : z≤1 := by dsimp [z];rw [div_le_one UR];exact_mod_cast (Nat.sub_le U L)
  have narrow : 2*d*(U-L)<U :=
    (Nat.mul_le_mul_right (U-L) (Nat.mul_le_mul_left 2 dw)).trans_lt near
  have nz : 2*(d:ℝ)*z<1 := by
    dsimp [z];rw [←mul_div_assoc,div_lt_one UR];exact_mod_cast narrow
  have powBound:=one_add_mul_le_pow (R:=ℝ) (a:=-z) (by linarith) d
  have id : 1 + -z = (L:ℝ)/U := by
    dsimp [z];push_cast [Nat.cast_sub lo];field_simp;ring
  rw [id,div_pow] at powBound
  have final : (1:ℝ)/2<(L:ℝ)^d/(U:ℝ)^d := by nlinarith
  have := (lt_div_iff₀ (pow_pos UR _)).mp final
  exact_mod_cast (show (U:ℝ)^d<2*(L:ℝ)^d by linarith)

theorem block_bounds {L U B d : ℕ} (hL:L≤B+1) (hU:B+d≤U) :
    L^d≤block B d ∧ block B d≤U^d := by
  constructor
  · simpa [block] using pow_card_le_prod (range d) (fun j=>B+1+j) L (fun i _=>by omega)
  · simpa [block] using prod_le_pow_card (range d) (fun j=>B+1+j) U (fun i hi=>by have:=mem_range.mp hi;omega)
theorem block_increasing {d : ℕ} (dp:0<d) : StrictMono (fun B=>block B d) := by
  intro b c bc
  exact prod_lt_prod (fun _ _=>by omega) (fun _ _=>by omega) ⟨0,mem_range.mpr dp,by omega⟩

theorem lengths_order {L U a a' d d' E F : ℕ} (lp:0<L) (scale:2*F^E≤L)
    (lo:L^d'≤a'.factorial) (hi:a.factorial≤U^d) (near:U^d<2*L^d)
    (ratio:a'.factorial≤a.factorial*F^E) (fp:0<F) : d'≤d := by
  by_contra! h
  have lower:L^d*L≤a'.factorial := by
    rw [←pow_succ];exact (Nat.pow_le_pow_right lp h).trans lo
  have upper : a'.factorial < (2*L^d)*F^E :=
    ratio.trans_lt (Nat.mul_lt_mul_of_pos_right (hi.trans_lt near) (pow_pos fp _))
  have bound : (2*L^d)*F^E≤L^d*L := by
    calc _ = L^d*(2*F^E) := by ring
         _ ≤ L^d*L := Nat.mul_le_mul_left _ scale
  omega
theorem indices_order {L U a a' d : ℕ} (ap:0<a) (lo:L^d≤a.factorial)
    (hi:a'.factorial≤U^d) (near:U^d<2*L^d) : a'≤a := by
  by_contra! h
  have big := Nat.factorial_le h
  rw [Nat.factorial_succ] at big
  have lt:a'.factorial<2*a.factorial:=(hi.trans_lt near).trans_le (Nat.mul_le_mul_left _ lo)
  have :=Nat.mul_le_mul_right a.factorial (show 2≤a+1 by omega)
  omega
end SuranyiSpacing

namespace SuranyiSpacing
/-- Two factorial products in the same short interval, with the indicated size
bounds, must be the same representation. Works also for interval length one. -/
theorem local_unique {L U W F K g A A' B B' d d' : ℕ}
    (rangeL : L≤U) (fp : 0<F) (dpos : 0<d) (dpos' : 0<d')
    (limit : d≤W) (limit' : d'≤W) (ap : 0<A) (ap' : 0<A')
    (small : A≤F) (small' : A'≤F)
    (lo : L≤B+1) (lo' : L≤B'+1) (hi : B+d≤U) (hi' : B'+d'≤U)
    (eq : block B d=A.factorial) (eq' : block B' d'=A'.factorial)
    (short : W<2^K) (tight : U-L<2^g) (near : 2*W*(U-L)<U)
    (large : 2*F^(W*K+Nat.log 2 F+1)≤L)
    (low : g+(W*K+Nat.log 2 F+1)≤A) (low' : g+(W*K+Nat.log 2 F+1)≤A') :
    A=A' ∧ B=B' ∧ d=d' := by
  let E:=W*K+Nat.log 2 F+1
  obtain ⟨j,hj,hv,hA⟩:=binary_anchor A B d K dpos (limit.trans_lt short) eq
  obtain ⟨j',hj',hv',hA'⟩:=binary_anchor A' B' d' K dpos' (limit'.trans_lt short) eq'
  have e1 : A≤(B+1+j).factorization 2+E := by
    have := Nat.mul_le_mul_right K limit
    have := Nat.log_mono_right (b:=2) small
    dsimp [E];omega
  have e2 : A'≤(B'+1+j').factorization 2+E := by
    have := Nat.mul_le_mul_right K limit'
    have := Nat.log_mono_right (b:=2) small'
    dsimp [E];omega
  change g+E≤A at low
  change g+E≤A' at low'
  have dv : 2^g∣B+1+j := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have dv' : 2^g∣B'+1+j' := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have same := nearby_multiples dv dv' tight (by omega) (by omega)
  rw [←same] at e2 hv'
  have dist : A'≤A+E := by omega
  have dist' : A≤A'+E := by omega
  have pair:=block_bounds (d:=d) lo hi
  have pair':=block_bounds (d:=d') lo' hi'
  rw [eq] at pair
  rw [eq'] at pair'
  have lp : 0<L := (Nat.mul_pos (by decide : 0<2) (pow_pos fp _)).trans_le large
  have nd:=narrow_powers rangeL near d limit
  have nd':=narrow_powers rangeL near d' limit'
  have sameD : d=d' := le_antisymm
    (lengths_order lp large pair.1 pair'.2 nd' (factorial_ratio fp small dist') fp)
    (lengths_order lp large pair'.1 pair.2 nd (factorial_ratio fp small' dist) fp)
  subst d'
  have sameA : A=A' := le_antisymm (indices_order ap' pair'.1 pair.2 nd) (indices_order ap pair.1 pair'.2 nd)
  subst A'
  exact ⟨rfl,(block_increasing dpos).injective (eq.trans eq'.symm),rfl⟩
#print axioms local_unique
end SuranyiSpacing

namespace SuranyiSpacing
open Finset
theorem basic_size {A B d : ℕ} (a : 0<A) (ab:A≤B) (eq : block B d=A.factorial) :
    let N:=B+d; let L:=Nat.log 2 N+1
    d≤A ∧ A≤d+2*L+1 ∧ d≤L*(2*L+1) := by
  dsimp only
  let L:=Nat.log 2 (B+d)+1
  have df : d.factorial≤A.factorial := by
    rw [←eq,Nat.factorial_eq_prod_range_add_one]
    exact Finset.prod_le_prod' (fun i _=>by omega)
  have da : d≤A := by
    by_contra! h
    exact (Nat.not_lt_of_ge df) ((Nat.factorial_lt a).mpr h)
  let c:=(B+d).choose d
  have cp:0<c:=Nat.choose_pos (by omega)
  have fac : A.factorial=c*d.factorial := by
    have H:=Nat.add_choose_mul_factorial_mul_factorial B d
    rw [← Nat.factorial_mul_ascFactorial B d] at H
    have H' : c*B.factorial*d.factorial = B.factorial*A.factorial := by
      rw [←eq];simpa only [c,block,Nat.ascFactorial_eq_prod_range] using H
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos B)
    calc _ = c*B.factorial*d.factorial := H'.symm
         _ = _ := by ring
  have val : A.factorial.factorization 2=c.factorization 2 + d.factorial.factorization 2 := by
    rw [fac,Nat.factorization_mul cp.ne' (Nat.factorial_ne_zero _)]
    rfl
  have valc : c.factorization 2≤Nat.log 2 (B+d):=Nat.factorization_choose_le_log
  have digA:=binary_error A
  have digd:=binary_error d
  have logA:=Nat.log_mono_right (b:=2) (show A≤B+d by omega)
  have excess : A≤d+2*L+1 := by dsimp [L];omega
  have lower : 2^d≤c := by
    apply Nat.le_of_mul_le_mul_right (c:=d.factorial) _ (Nat.factorial_pos _)
    rw [←fac,←eq,Nat.factorial_eq_prod_range_add_one]
    calc 2^d*(∏ i ∈ range d,(i+1))=∏ i ∈ range d, 2*(i+1) := by simp [Finset.prod_mul_distrib]
         _ ≤ _ := Finset.prod_le_prod' (fun i hi=>by have:=Finset.mem_range.mp hi;omega)
  have upper : c≤A^(A-d) := by
    apply Nat.le_of_mul_le_mul_right (c:=d.factorial) _ (Nat.factorial_pos _)
    rw [←fac]
    have eqA : d+(A-d)=A := by omega
    calc A.factorial = d.factorial*(d+1).ascFactorial (A-d) := by rw [Nat.factorial_mul_ascFactorial,eqA]
         _ ≤ A^(A-d)*d.factorial := by
           rw [Nat.mul_comm d.factorial]
           exact Nat.mul_le_mul_right _ (by simpa only [eqA] using Nat.ascFactorial_le_pow_add d (A-d))
  have small : A≤2^L := (show A≤B+d by omega).trans (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
  have p := lower.trans (upper.trans (Nat.pow_le_pow_left small (A-d)))
  rw [←pow_mul] at p
  have dcap := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp p
  exact ⟨da,excess,dcap.trans (Nat.mul_le_mul_left _ (by omega))⟩
#print axioms basic_size
end SuranyiSpacing

namespace SuranyiSpacing
/-- Compare the size of a factorial and a product of d factors above 2^l. -/
theorem magnitude {A B d l f : ℕ} (low:2^l≤B+1) (high:A≤2^f) (eq : block B d=A.factorial) :
    l*d≤f*A := by
  have bnd:=(block_bounds (d:=d) low (le_refl (B+d))).1
  rw [eq] at bnd
  apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
  rw [pow_mul,pow_mul]
  exact bnd.trans ((Nat.factorial_le_pow A).trans (Nat.pow_le_pow_left high _))
/-- Bounds for all witnesses in a binary size band, obtained from the binomial
valuation bound and elementary size comparison. -/
theorem dyadic_size {A B d l h f : ℕ} (ap : 0<A) (ab : A≤B) (low:2^l≤B+1)
    (high:B+d<2^h) (eq : block B d=A.factorial)
    (fpos : 0<f) (fbound : (h+1)*(2*h+1)≤2^f)
    (lbig : 2*f≤l) (hcomp:4*h+2≤6*l) :
    A≤4*h+2 ∧ d≤6*f := by
  have npos : B+d≠0:=by omega
  have bin : Nat.log 2 (B+d)+1≤h := Nat.log_lt_of_lt_pow npos high
  obtain ⟨_,ea,ed⟩:=basic_size ap ab eq
  have Ax : A≤d+(2*h+1) := by omega
  have Dx : d≤h*(2*h+1) := ed.trans (Nat.mul_le_mul bin (by omega))
  have Ax0 : A≤(h+1)*(2*h+1) := by nlinarith only [Ax,Dx]
  have mag:=magnitude low (Ax0.trans fbound) eq
  have dd : d*2≤A := by
    apply Nat.le_of_mul_le_mul_right (c:=f) _ fpos
    calc d*2*f = d*(2*f) := Nat.mul_assoc _ _ _
         _ ≤ d*l := Nat.mul_le_mul_left _ lbig
         _ ≤ A*f := by simpa [Nat.mul_comm] using mag
  have amax:A≤4*h+2 := by omega
  refine ⟨amax,?_⟩
  apply Nat.le_of_mul_le_mul_right (c:=l) _ (by omega)
  calc d*l ≤ A*f := by simpa [Nat.mul_comm] using mag
       _ ≤ (6*l)*f := Nat.mul_le_mul_right f (amax.trans hcomp)
       _ = (6*f)*l := by ring

/-- Finite interval certificate for separation. The hypotheses constrain only
the interval and its size parameters. The quantified solutions are unrestricted
apart from their position in the interval, positive lengths and A ≤ B. -/
theorem dyadic_interval_unique {L U l h f w K g dmin A B d A' B' d' : ℕ}
    (rangeL : L≤U) (low : 2^l≤L) (high : U<2^h)
    (fpos : 0<f) (fbound : (h+1)*(2*h+1)≤2^f)
    (lbig : 2*f≤l) (hcomp:4*h+2≤6*l)
    (wpos : 0<w) (wbig : 4*h+2≤2^w)
    (short : 6*f<2^K) (tight:U-L<2^g) (near:2*(6*f)*(U-L)<U)
    (scale:2*(4*h+2)^(6*f*K+Nat.log 2 (4*h+2)+1)≤L)
    (sizes:w*(g+(6*f*K+Nat.log 2 (4*h+2)+1))≤l*dmin)
    (dp:0<dmin) (dh:dmin≤d) (dh':dmin≤d')
    (ap:0<A) (ab:A≤B) (ap':0<A') (ab':A'≤B')
    (lo:L≤B+1) (lo':L≤B'+1) (hi:B+d≤U) (hi':B'+d'≤U)
    (eq:block B d=A.factorial) (eq':block B' d'=A'.factorial) :
    A=A' ∧ B=B' ∧ d=d' := by
  have s1 := dyadic_size ap ab (low.trans lo) (hi.trans_lt high) eq fpos fbound lbig hcomp
  have s2 := dyadic_size ap' ab' (low.trans lo') (hi'.trans_lt high) eq' fpos fbound lbig hcomp
  have m1:=magnitude (low.trans lo) (s1.1.trans wbig) eq
  have m2:=magnitude (low.trans lo') (s2.1.trans wbig) eq'
  apply local_unique rangeL (by omega) (dp.trans_le dh) (dp.trans_le dh') s1.2 s2.2 ap ap' s1.1 s2.1 lo lo' hi hi' eq eq' short tight near scale
  · have bound:=sizes.trans ((Nat.mul_le_mul_left l dh).trans m1)
    exact Nat.le_of_mul_le_mul_left bound wpos
  · have bound:=sizes.trans ((Nat.mul_le_mul_left l dh').trans m2)
    exact Nat.le_of_mul_le_mul_left bound wpos
#print axioms dyadic_interval_unique
end SuranyiSpacing

namespace SuranyiSpacing
/-- An explicit instance far beyond previously tested factorial indices.
All exponent comparisons stay symbolic, even though the window is enormous. -/
theorem explicit_window {L U A A' B B' d d' : ℕ}
    (ordered : L≤U) (lower : 2^1099511627776≤L) (upper : U<2^1099511627780)
    (width : U-L<2^50000000000)
    (dp:2≤d) (dp':2≤d') (ap:0<A) (ab:A≤B) (ap':0<A') (ab':A'≤B')
    (lo:L≤B+1) (lo':L≤B'+1) (hi:B+d≤U) (hi':B'+d'≤U)
    (eq:block B d=A.factorial) (eq':block B' d'=A'.factorial) :
    A=A' ∧ B=B' ∧ d=d' := by
  let h:=1099511627780
  let l:=1099511627776
  let f:=82
  let w:=43
  let K:=9
  let g:=50000000000
  have two : 0<(2:ℕ) := by decide
  have big : 4*h+2≤2^w := by decide
  have gap : 2*(6*f)*(U-L)<U := by
    calc 2*(6*f)*(U-L) < 2*(6*f)*2^g := Nat.mul_lt_mul_of_pos_left width (by decide)
         _ ≤ 2^10*2^g := Nat.mul_le_mul_right _ (by decide)
         _ = 2^(10+g) := (pow_add _ _ _).symm
         _ ≤ 2^l := Nat.pow_le_pow_right two (by decide)
         _ ≤ U := lower.trans ordered
  have scale : 2*(4*h+2)^(6*f*K+Nat.log 2 (4*h+2)+1)≤L := by
    let E:=6*f*K+Nat.log 2 (4*h+2)+1
    change 2*(4*h+2)^E≤L
    calc 2*(4*h+2)^E ≤ 2*(2^w)^E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big E)
         _ = 2^(w*E+1) := by rw [pow_succ (2:ℕ) (w*E),pow_mul]; exact Nat.mul_comm _ _
         _ ≤ 2^l := Nat.pow_le_pow_right two (by decide)
         _ ≤ L := lower
  exact dyadic_interval_unique (l:=l) (h:=h) (f:=f) (w:=w) (K:=K) (g:=g) (dmin:=2)
    ordered lower upper (by decide) (by decide) (by decide) (by decide) (by decide) big
    (by decide) width gap scale (by decide) (by decide) dp dp' ap ab ap' ab' lo lo' hi hi' eq eq'
#print axioms explicit_window
end SuranyiSpacing

