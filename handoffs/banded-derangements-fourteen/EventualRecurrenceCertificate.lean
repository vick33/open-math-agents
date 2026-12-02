import Mathlib

/-!
A finite modular certificate for the least eventual recurrence order of
an integer sequence. Cross-multiplication first certifies the reduced
modular generating function; primitive integer coefficients then allow
any putative rational recurrence to be reduced modulo the same prime.
-/

namespace OMA.EventualRecurrenceCertificate

open Polynomial PowerSeries

private theorem coeff_mul_eq_from_prefix {R : Type*} [CommSemiring R]
    {f g h : PowerSeries R} {n N : ℕ} (hn : n < N)
    (he : ∀ i < N, PowerSeries.coeff i g = PowerSeries.coeff i h) :
    PowerSeries.coeff n (f*g) = PowerSeries.coeff n (f*h) := by
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  rw [he i.2 (by omega)]

private theorem polynomial_eq_from_prefix {R : Type*} [Semiring R]
    {f g : R[X]} {N : ℕ} (hf : f.natDegree < N) (hg : g.natDegree < N)
    (he : ∀ i < N, f.coeff i = g.coeff i) : f=g := by
  ext i
  by_cases hi : i<N
  · exact he i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),
      coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i)]

/-- A proper integral generating-function presentation and a candidate
modular fraction that agrees in its first 2D coefficient equations
suffice to certify the entire modular presentation. -/
theorem exact_modular_presentation {p D : ℕ} [Fact p.Prime]
    (S : PowerSeries ℤ) (A B : ℤ[X]) (P Q : (ZMod p)[X])
    (hB0 : B.coeff 0=1) (hA : A.natDegree < D) (hB : B.natDegree ≤ D)
    (hP : P.natDegree < D) (hQ : Q.natDegree ≤ D)
    (hfull : (B : PowerSeries ℤ)*S = (A : PowerSeries ℤ))
    (hprefix : ∀ i < 2*D,
      PowerSeries.coeff i ((Q : PowerSeries (ZMod p)) *
        PowerSeries.map (Int.castRingHom (ZMod p)) S) = P.coeff i) :
    (Q : PowerSeries (ZMod p)) * PowerSeries.map (Int.castRingHom (ZMod p)) S =
      (P : PowerSeries (ZMod p)) := by
  let f := Int.castRingHom (ZMod p)
  let a := A.map f
  let b := B.map f
  let s := PowerSeries.map f S
  have hfull' : (b : PowerSeries (ZMod p))*s = (a : PowerSeries (ZMod p)) := by
    have h := congrArg (PowerSeries.map f) hfull
    simpa [a,b,s] using h
  have hd₁ : (Q*a).natDegree < 2*D := by
    have ha : a.natDegree ≤ A.natDegree := Polynomial.natDegree_map_le
    have hd := Polynomial.natDegree_mul_le (p := Q) (q := a)
    omega
  have hd₂ : (b*P).natDegree < 2*D := by
    have hb : b.natDegree ≤ B.natDegree := Polynomial.natDegree_map_le
    have hd := Polynomial.natDegree_mul_le (p := b) (q := P)
    omega
  have he : Q*a=b*P := by
    apply polynomial_eq_from_prefix hd₁ hd₂
    intro i hi
    have hc : ((Q*a : (ZMod p)[X]) : PowerSeries (ZMod p)) =
        (b : PowerSeries (ZMod p))*((Q : PowerSeries (ZMod p))*s) := by
      rw [Polynomial.coe_mul,← hfull']
      ring
    rw [← Polynomial.coeff_coe (Q*a) i,← Polynomial.coeff_coe (b*P) i,
      hc,Polynomial.coe_mul]
    exact coeff_mul_eq_from_prefix hi
      (fun j hj => by simpa [s,f] using hprefix j hj)
  have he' : (b : PowerSeries (ZMod p))*((Q : PowerSeries (ZMod p))*s) =
      (b : PowerSeries (ZMod p))*(P : PowerSeries (ZMod p)) := by
    calc
      _ = (Q : PowerSeries (ZMod p))*((b : PowerSeries (ZMod p))*s) := by ring
      _ = ((Q*a : (ZMod p)[X]) : PowerSeries (ZMod p)) := by
        rw [hfull',Polynomial.coe_mul]
      _ = _ := by rw [he,Polynomial.coe_mul]
  have hb₀ : (b : PowerSeries (ZMod p)) ≠ 0 := by
    intro hb
    have hx : b.coeff 0 = 0 := by
      rw [← Polynomial.coeff_coe b 0,hb,map_zero]
    simp [b,f,hB0] at hx
  exact mul_left_cancel₀ hb₀ he'


/-- Multiplication leaves only finitely many nonzero coefficients. This
is the generating-function version of an eventual linear recurrence. -/
def EventuallyAnnihilates {R : Type*} [CommSemiring R] (E : R[X]) (S : PowerSeries R) : Prop :=
  ∃ N : ℕ, ∀ i ≥ N, PowerSeries.coeff i ((E : PowerSeries R)*S) = 0

private theorem modular_nonzero_of_primitive {p : ℕ} [Fact p.Prime] {E : ℤ[X]}
    (hE : E.IsPrimitive) : E.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro hz
  have hd : (p:ℤ) ∣ E.content := by
    apply (Polynomial.dvd_content_iff_C_dvd).mpr
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hc := congrArg (fun E : (ZMod p)[X] => E.coeff i) hz
    simpa using hc
  rw [hE.content_eq_one] at hd
  exact (Fact.out : p.Prime).not_dvd_one
    (Int.natCast_dvd_natCast.mp (show (p:ℤ) ∣ ((1:ℕ):ℤ) from hd))

/-- Clearing denominators and dividing out content preserves an
eventual relation and allows it to be reduced nontrivially at any prime. -/
theorem modular_relation_of_rational {p : ℕ} [Fact p.Prime] (S : PowerSeries ℤ)
    (E : ℚ[X]) (hE : E ≠ 0)
    (hr : EventuallyAnnihilates E (PowerSeries.map (algebraMap ℤ ℚ) S)) :
    ∃ C : (ZMod p)[X], C ≠ 0 ∧ C.natDegree ≤ E.natDegree ∧
      EventuallyAnnihilates C (PowerSeries.map (Int.castRingHom (ZMod p)) S) := by
  let f := algebraMap ℤ ℚ
  let a := PowerSeries.map f S
  let clear : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) E
  let prim := clear.primPart
  obtain ⟨b,hb,hbE⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) E
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hbq : f b ≠ 0 := by
    change (b : ℚ) ≠ 0
    exact Int.cast_ne_zero.mpr hb0
  have hscale : clear.map f = Polynomial.C (f b) * E := by
    change clear.map f = b • E at hbE
    rw [hbE, Algebra.smul_def]
    rfl
  have hclr : clear ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hscale
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hbq) hE) hscale.symm
  have hc : f clear.content ≠ 0 := by
    change (↑clear.content:ℚ) ≠ 0
    exact_mod_cast (show clear.content ≠ 0 from fun h =>
      hclr (Polynomial.content_eq_zero_iff.mp h))
  have hprim : clear.map f = Polynomial.C (f clear.content) * prim.map f := by
    have hh := congrArg (Polynomial.map f) clear.eq_C_content_mul_primPart
    simpa [prim] using hh
  have hdeg : prim.natDegree ≤ E.natDegree := by
    rw [show prim.natDegree = clear.natDegree from Polynomial.natDegree_primPart clear]
    exact Polynomial.le_natDegree_of_mem_supp _ (
      IsLocalization.integerNormalization_support (nonZeroDivisors ℤ) E
        (Polynomial.natDegree_mem_support_of_nonzero hclr))

  obtain ⟨N,hN⟩ := hr
  have hprod :
      PowerSeries.C (f clear.content) * ((prim.map f : PowerSeries ℚ)*a) =
        PowerSeries.C (f b) * ((E : PowerSeries ℚ)*a) := by
    calc
      _ = (clear.map f : PowerSeries ℚ)*a := by
        rw [hprim,Polynomial.coe_mul,Polynomial.coe_C,mul_assoc]
      _ = _ := by rw [hscale,Polynomial.coe_mul,Polynomial.coe_C,mul_assoc]
  have hcoeff_Z (i : ℕ) (hi : N ≤ i) :
      PowerSeries.coeff i ((prim : PowerSeries ℤ)*S) = 0 := by
    have hh : PowerSeries.coeff i
        (PowerSeries.C (f clear.content)*((prim.map f : PowerSeries ℚ)*a)) =
        PowerSeries.coeff i (PowerSeries.C (f b)*((E : PowerSeries ℚ)*a)) :=
      congrArg (PowerSeries.coeff i) hprod
    rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,hN i hi,mul_zero] at hh
    have hq := (mul_eq_zero.mp hh).resolve_left hc
    have heq : (prim.map f : PowerSeries ℚ)*a =
        PowerSeries.map f ((prim : PowerSeries ℤ)*S) := by simp [a]
    rw [heq,PowerSeries.coeff_map] at hq
    exact (IsFractionRing.injective ℤ ℚ) (by simpa using hq)
  let modp := Int.castRingHom (ZMod p)
  refine ⟨prim.map modp, modular_nonzero_of_primitive (Polynomial.isPrimitive_primPart _),
    Polynomial.natDegree_map_le.trans hdeg, N, ?_⟩
  intro i hi
  have heq : (prim.map modp : PowerSeries (ZMod p))*PowerSeries.map modp S =
      PowerSeries.map modp ((prim : PowerSeries ℤ)*S) := by simp
  rw [heq,PowerSeries.coeff_map,hcoeff_Z i hi,map_zero]


private theorem polynomial_of_eventual {R : Type*} [CommSemiring R]
    {E : R[X]} {S : PowerSeries R} (h : EventuallyAnnihilates E S) :
    ∃ U : R[X], ((U : PowerSeries R)) = (E : PowerSeries R)*S := by
  obtain ⟨N,hN⟩ := h
  let T := (E : PowerSeries R)*S
  refine ⟨PowerSeries.trunc N T,PowerSeries.ext fun i => ?_⟩
  rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc]
  by_cases hi : i<N
  · rw [if_pos hi]
  · rw [if_neg hi,hN i (by omega)]

/-- The denominator of a reduced presentation divides the polynomial
of any nonzero eventual recurrence, even if it starts arbitrarily late. -/
theorem reduced_denominator_dvd {F : Type*} [Field F] {S : PowerSeries F}
    {P Q E : F[X]} (hcoprime : IsCoprime P Q)
    (hS : (Q : PowerSeries F)*S = (P : PowerSeries F))
    (h : EventuallyAnnihilates E S) : Q ∣ E := by
  obtain ⟨U,hU⟩ := polynomial_of_eventual h
  have he : Q*U = E*P := by
    apply Polynomial.coe_injective F
    simp only [Polynomial.coe_mul]
    rw [hU,← hS]
    ring
  exact hcoprime.symm.dvd_of_dvd_mul_right ⟨U,he.symm⟩

/-- A proper integral order-D presentation and a reduced degree-D
presentation modulo p certified on 2D coefficient equations prove
that D is the least eventual recurrence order over the rationals. -/
theorem least_eventual_order_certified {p D : ℕ} [Fact p.Prime]
    (S : PowerSeries ℤ) (A B : ℤ[X]) (P Q : (ZMod p)[X])
    (hB0 : B.coeff 0=1) (hA : A.natDegree < D) (hB : B.natDegree ≤ D)
    (hP : P.natDegree < D) (hQ : Q.natDegree = D) (hcoprime : IsCoprime P Q)
    (hfull : (B : PowerSeries ℤ)*S = (A : PowerSeries ℤ))
    (hprefix : ∀ i < 2*D,
      PowerSeries.coeff i ((Q : PowerSeries (ZMod p))*
        PowerSeries.map (Int.castRingHom (ZMod p)) S) = P.coeff i) :
    let T := PowerSeries.map (algebraMap ℤ ℚ) S
    (∃ E : ℚ[X], E ≠ 0 ∧ E.natDegree = D ∧ EventuallyAnnihilates E T) ∧
      (∀ E : ℚ[X], E ≠ 0 → EventuallyAnnihilates E T → D ≤ E.natDegree) := by
  let f := algebraMap ℤ ℚ
  let T := PowerSeries.map f S
  let E := B.map f
  have hp := exact_modular_presentation S A B P Q hB0 hA hB hP hQ.le hfull hprefix
  have lower (G : ℚ[X]) (hG : G ≠ 0) (h : EventuallyAnnihilates G T) :
      D ≤ G.natDegree := by
    obtain ⟨C,hC,hdeg,hevent⟩ := modular_relation_of_rational (p := p) S G hG h
    have hd := Polynomial.natDegree_le_of_dvd
      (reduced_denominator_dvd hcoprime hp hevent) hC
    rw [hQ] at hd
    exact hd.trans hdeg
  have hE : E ≠ 0 := by
    intro he
    have hh := congrArg (fun G : ℚ[X] => G.coeff 0) he
    simp [E,f,hB0] at hh
  have hEdeg : E.natDegree ≤ D := Polynomial.natDegree_map_le.trans hB
  have hEvent : EventuallyAnnihilates E T := by
    have hmap : (E : PowerSeries ℚ)*T = (A.map f : PowerSeries ℚ) := by
      have hh := congrArg (PowerSeries.map f) hfull
      simpa [E,T] using hh
    refine ⟨D,fun i hi => ?_⟩
    rw [hmap,Polynomial.coeff_coe,Polynomial.coeff_map,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hA.trans_le hi),map_zero]
  exact ⟨⟨E,hE,le_antisymm hEdeg (lower E hE hEvent),hEvent⟩,lower⟩


open scoped BigOperators

/-- A forward order-d recurrence with fixed coefficients, allowed to
start at any finite index. -/
def HasForwardRecurrence {R : Type*} [CommRing R] (S : PowerSeries R) (d : ℕ) : Prop :=
  ∃ (c : Fin d → R) (N : ℕ), ∀ n ≥ N,
    PowerSeries.coeff (n+d) S =
      ∑ j : Fin d, c j * PowerSeries.coeff (n+j.val) S

private noncomputable def forwardDenominator {R : Type*} [CommRing R] {d : ℕ} (c : Fin d → R) : R[X] :=
  1 + ∑ j : Fin d, Polynomial.monomial (d-j.val) (-(c j))

private theorem forwardDenominator_constant {R : Type*} [CommRing R] {d : ℕ} (c : Fin d → R) :
    (forwardDenominator c).coeff 0 = 1 := by
  unfold forwardDenominator
  rw [Polynomial.coeff_add,Polynomial.coeff_one,Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_monomial,show ∀ j : Fin d, d-j.val ≠ 0 from
    fun j => by have := j.isLt; omega]

private theorem forwardDenominator_degree {R : Type*} [CommRing R] {d : ℕ} (c : Fin d → R) :
    (forwardDenominator c).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  unfold forwardDenominator
  rw [Polynomial.coeff_add,Polynomial.coeff_one,Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_monomial,show i ≠ 0 by omega,
    show ∀ j : Fin d, d-j.val ≠ i by intro j; omega]

private theorem forwardDenominator_coeff_mul {R : Type*} [CommRing R] (S : PowerSeries R)
    {d : ℕ} (c : Fin d → R) (n : ℕ) :
    PowerSeries.coeff (n+d) ((forwardDenominator c : PowerSeries R)*S) =
      PowerSeries.coeff (n+d) S - ∑ j : Fin d, c j * PowerSeries.coeff (n+j.val) S := by
  have he : (forwardDenominator c : PowerSeries R) =
      1 + ∑ j : Fin d, PowerSeries.monomial (d-j.val) (-(c j)) := by
    change Polynomial.coeToPowerSeries.ringHom
      (1 + ∑ j : Fin d, Polynomial.monomial (d-j.val) (-(c j))) = _
    simp only [map_add,map_one,map_sum,Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_monomial]
  have hm (j : Fin d) :
      PowerSeries.coeff (n+d) (PowerSeries.monomial (d-j.val) (-(c j))*S) =
        -(c j * PowerSeries.coeff (n+j.val) S) := by
    rw [PowerSeries.monomial_eq_C_mul_X_pow,mul_assoc,PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul',if_pos (show d-j.val ≤ n+d by omega)]
    have hi : n+d-(d-j.val)=n+j.val := by have := j.isLt; omega
    rw [hi,neg_mul]
  rw [he,add_mul,one_mul,Finset.sum_mul,map_add,map_sum]
  simp only [hm,Finset.sum_neg_distrib,sub_eq_add_neg]

/-- Every forward recurrence yields a normalized polynomial annihilator
of degree at most its stated lag length. -/
theorem annihilator_of_forward {R : Type*} [CommRing R] (S : PowerSeries R) (d : ℕ)
    (h : HasForwardRecurrence S d) :
    ∃ B : R[X], B.coeff 0 = 1 ∧ B.natDegree ≤ d ∧ EventuallyAnnihilates B S := by
  obtain ⟨c,N,hc⟩ := h
  refine ⟨forwardDenominator c,forwardDenominator_constant c,forwardDenominator_degree c,
    N+d,fun i hi => ?_⟩
  let n := i-d
  have hi' : n+d=i := by dsimp [n]; omega
  have hn : N ≤ n := by dsimp [n]; omega
  rw [← hi',forwardDenominator_coeff_mul,hc n hn,sub_self]

/-- A global forward recurrence gives a proper integral presentation
when instantiated over the integers. -/
theorem proper_presentation_of_forward {R : Type*} [CommRing R] (S : PowerSeries R)
    {d : ℕ} (hd : 0 < d) (c : Fin d → R)
    (h : ∀ n, PowerSeries.coeff (n+d) S =
      ∑ j : Fin d, c j * PowerSeries.coeff (n+j.val) S) :
    ∃ A B : R[X], B.coeff 0 = 1 ∧ A.natDegree < d ∧ B.natDegree ≤ d ∧
      (B : PowerSeries R)*S = (A : PowerSeries R) := by
  let B := forwardDenominator c
  let T := (B : PowerSeries R)*S
  refine ⟨PowerSeries.trunc d T,B,forwardDenominator_constant c,?_,
    forwardDenominator_degree c,?_⟩
  · simpa only [Nat.sub_add_cancel (show 1 ≤ d from hd)] using
      PowerSeries.natDegree_trunc_lt T (d-1)
  · apply PowerSeries.ext
    intro i
    rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc]
    by_cases hi : i < d
    · rw [if_pos hi]
    · rw [if_neg hi]
      let n := i-d
      have hh : n+d=i := by dsimp [n]; omega
      change PowerSeries.coeff i ((forwardDenominator c : PowerSeries R)*S) = 0
      rw [← hh,forwardDenominator_coeff_mul,h,sub_self]

/-- The lower-bound part of a certificate applies to forward recurrences,
without restricting their first valid index. -/
theorem forward_order_lower_of_annihilator_lower (T : PowerSeries ℚ) (D d : ℕ)
    (lower : ∀ E : ℚ[X], E ≠ 0 → EventuallyAnnihilates E T → D ≤ E.natDegree)
    (h : HasForwardRecurrence T d) : D ≤ d := by
  obtain ⟨E,hE,hdeg,he⟩ := annihilator_of_forward T d h
  have hEn : E ≠ 0 := by
    intro hz
    simp [hz] at hE
  exact (lower E hEn he).trans hdeg


/-- Sequence obtained from powers of an integral transfer matrix and
an integral linear observation. -/
noncomputable def transferSeries {D : ℕ} (T : Matrix (Fin D) (Fin D) ℤ)
    (observe : Matrix (Fin D) (Fin D) ℤ →ₗ[ℤ] ℤ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => observe (T^n))

/-- Cayley-Hamilton gives the normalized global recurrence of the
indicated transfer dimension. -/
theorem transferSeries_forward {D : ℕ} (T : Matrix (Fin D) (Fin D) ℤ)
    (observe : Matrix (Fin D) (Fin D) ℤ →ₗ[ℤ] ℤ) (n : ℕ) :
    PowerSeries.coeff (n+D) (transferSeries T observe) =
      ∑ j : Fin D, -(T.charpoly.coeff j.val) *
        PowerSeries.coeff (n+j.val) (transferSeries T observe) := by
  have hd : T.charpoly.natDegree = D := by
    rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  have hlead : T.charpoly.coeff D = 1 := by
    have h := (Matrix.charpoly_monic T).coeff_natDegree
    rw [hd] at h
    exact h
  have hsum' : (∑ j ∈ Finset.range (D+1), (T.charpoly.coeff j) • T^j) = 0 := by
    rw [← show Polynomial.aeval T T.charpoly =
        ∑ j ∈ Finset.range (D+1), (T.charpoly.coeff j) • T^j by
      rw [Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range,hd]
      simp only [Algebra.smul_def]]
    exact Matrix.aeval_self_charpoly T
  rw [Finset.sum_range_succ,hlead,one_smul,← Fin.sum_univ_eq_sum_range] at hsum'
  have hsum : T^D = ∑ j : Fin D, -(T.charpoly.coeff j.val) • T^j.val := by
    simpa only [neg_smul,Finset.sum_neg_distrib] using eq_neg_of_add_eq_zero_right hsum'
  simp only [transferSeries,PowerSeries.coeff_mk]
  rw [pow_add T n D,hsum,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Algebra.mul_smul_comm,map_smul,← pow_add]
  rfl

theorem proper_presentation_of_transfer {D : ℕ} (hD : 0 < D)
    (T : Matrix (Fin D) (Fin D) ℤ)
    (observe : Matrix (Fin D) (Fin D) ℤ →ₗ[ℤ] ℤ) :
    ∃ A B : ℤ[X], B.coeff 0 = 1 ∧ A.natDegree < D ∧ B.natDegree ≤ D ∧
      (B : PowerSeries ℤ)*transferSeries T observe = (A : PowerSeries ℤ) :=
  proper_presentation_of_forward _ hD _ (transferSeries_forward T observe)

/-- A finite modular certificate of full denominator degree proves the
least forward recurrence order of the transfer sequence over ℚ,
for recurrences starting at any index. -/
theorem transfer_least_forward_order_certified {p D : ℕ} [Fact p.Prime] (hD : 0 < D)
    (T : Matrix (Fin D) (Fin D) ℤ)
    (observe : Matrix (Fin D) (Fin D) ℤ →ₗ[ℤ] ℤ)
    (P Q : (ZMod p)[X]) (hP : P.natDegree < D) (hQ : Q.natDegree = D)
    (hcoprime : IsCoprime P Q)
    (hprefix : ∀ i < 2*D,
      PowerSeries.coeff i ((Q : PowerSeries (ZMod p))*
        PowerSeries.map (Int.castRingHom (ZMod p)) (transferSeries T observe)) =
        P.coeff i) :
    let S := PowerSeries.map (algebraMap ℤ ℚ) (transferSeries T observe)
    HasForwardRecurrence S D ∧
      ∀ d : ℕ, HasForwardRecurrence S d → D ≤ d := by
  let S := PowerSeries.map (algebraMap ℤ ℚ) (transferSeries T observe)
  obtain ⟨A,B,hB0,hA,hB,hfull⟩ := proper_presentation_of_transfer hD T observe
  have lower := (least_eventual_order_certified _ A B P Q hB0 hA hB hP hQ hcoprime
    hfull hprefix).2
  constructor
  · refine ⟨fun j => (algebraMap ℤ ℚ) (-(T.charpoly.coeff j.val)),0,fun n _ => ?_⟩
    change PowerSeries.coeff (n+D) S =
      ∑ j : Fin D, (algebraMap ℤ ℚ) (-(T.charpoly.coeff j.val)) *
        PowerSeries.coeff (n+j.val) S
    simp only [S,PowerSeries.coeff_map]
    simpa only [map_sum,map_mul] using
      congrArg (algebraMap ℤ ℚ) (transferSeries_forward T observe n)
  · intro d hd
    exact forward_order_lower_of_annihilator_lower S D d lower hd

end OMA.EventualRecurrenceCertificate

#print axioms OMA.EventualRecurrenceCertificate.exact_modular_presentation

#print axioms OMA.EventualRecurrenceCertificate.modular_relation_of_rational
#print axioms OMA.EventualRecurrenceCertificate.reduced_denominator_dvd
#print axioms OMA.EventualRecurrenceCertificate.least_eventual_order_certified
#print axioms OMA.EventualRecurrenceCertificate.forward_order_lower_of_annihilator_lower
#print axioms OMA.EventualRecurrenceCertificate.proper_presentation_of_forward
#print axioms OMA.EventualRecurrenceCertificate.proper_presentation_of_transfer
#print axioms OMA.EventualRecurrenceCertificate.transfer_least_forward_order_certified
