import Mathlib
import OMAStatements.S_oeis_a054767

/-!
The Artin-Schreier polynomial over the prime field is irreducible.
For a root of an irreducible factor of degree d, the d-th Frobenius
iterate adds d to the root and also fixes it. Thus the factor degree
is divisible by the characteristic.
-/

open Polynomial
open scoped BigOperators

namespace BellArtinPeriod

/-- The Artin-Schreier polynomial controlling Bell periods modulo p. -/
noncomputable def artinSchreier (p : ℕ) : Polynomial (ZMod p) := X ^ p - X - 1

private theorem natDegree_artinSchreier {p : ℕ} (hp : p.Prime) :
    (artinSchreier p).natDegree = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hx : ((X : Polynomial (ZMod p)) ^ p).natDegree = p := by simp [natDegree_pow]
  have hmid : ((X : Polynomial (ZMod p)) ^ p - X).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, hx]; exact hp.one_lt), hx]
  unfold artinSchreier
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [hmid, hp.pos]), hmid]

private theorem positive_natDegree_of_nonunit {K : Type*} [Field K] {g : K[X]}
    (h0 : g ≠ 0) (hunit : ¬ IsUnit g) : 0 < g.natDegree := by
  by_contra! h
  have hdeg : g.natDegree = 0 := by omega
  apply hunit
  exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree h0, hdeg]; rfl)

private theorem degree_irreducible_factor {p : ℕ} (hp : p.Prime) {g : Polynomial (ZMod p)}
    (hg : Irreducible g) (hd : g ∣ artinSchreier p) : p ≤ g.natDegree := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Irreducible g) := ⟨hg⟩
  let K := AdjoinRoot g
  let _ : Field K := AdjoinRoot.instField
  let _ : Fintype K := Module.fintypeOfFintype (AdjoinRoot.powerBasis hg.ne_zero).basis
  let _ : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  let r : K := AdjoinRoot.root g
  have hr0 : aeval r (artinSchreier p) = 0 := by
    exact (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_eq_zero.mpr hd)
  have he : r ^ p - r - 1 = 0 := by
    simpa only [artinSchreier, map_sub, map_pow, aeval_X, map_one] using hr0
  have hpow : r ^ p = r + 1 := by
    calc
      _ = (r ^ p - r - 1) + r + 1 := by ring
      _ = _ := by rw [he, zero_add]
  have hFrob (d : ℕ) : r ^ (p ^ d) = r + (d : K) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hd' : ((d : K) ^ p) = d := by
        calc
          _ = algebraMap (ZMod p) K ((d : ZMod p) ^ p) := by rw [map_pow, map_natCast]
          _ = _ := by rw [ZMod.pow_card]; simp
      rw [pow_succ p d, pow_mul, ih, add_pow_char, hpow, hd', Nat.cast_succ]
      ring
  have hcard : Fintype.card K = p ^ g.natDegree := by
    rw [← FiniteField.pow_finrank_eq_card p K]
    congr 1
    exact finrank_quotient_span_eq_natDegree
  have hr := FiniteField.pow_card r
  rw [hcard, hFrob] at hr
  have hzero : (g.natDegree : K) = 0 := add_left_cancel (show r + (g.natDegree : K) = r + 0 by simpa using hr)
  have hdiv := (CharP.cast_eq_zero_iff K p _).mp hzero
  exact Nat.le_of_dvd (positive_natDegree_of_nonunit hg.ne_zero hg.not_isUnit) hdiv

/-- The Artin-Schreier polynomial X^p-X-1 is irreducible over the prime field. -/
theorem irreducible_artinSchreier {p : ℕ} (hp : p.Prime) : Irreducible (artinSchreier p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdeg := natDegree_artinSchreier hp
  have h0 : artinSchreier p ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hdeg
    exact hp.ne_zero hdeg.symm
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.isUnit_iff_degree_eq_zero.mp hu
    rw [degree_eq_natDegree h0, hdeg] at this
    exact hp.ne_zero (by exact_mod_cast this)
  · intro a b he
    by_contra! hnu
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at he; exact h0 he
    have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at he; exact h0 he
    obtain ⟨g, hg, hga⟩ := WfDvdMonoid.exists_irreducible_factor hnu.1 ha0
    have hga' : g ∣ artinSchreier p := he ▸ hga.trans (dvd_mul_right a b)
    have hgdeg := (degree_irreducible_factor hp hg hga').trans (natDegree_le_of_dvd hga ha0)
    have hbpos := positive_natDegree_of_nonunit hb0 hnu.2
    rw [he, natDegree_mul ha0 hb0] at hdeg
    omega

#print axioms irreducible_artinSchreier

end BellArtinPeriod


/-!
The umbral identity and its implementation are from @ppleskov’s merged
Touchard–Hall proof `proofs/oeis-a054767.R1.H1.lean` (upstream PR #27378,
proof blob 21b44a5668bee688cd9d76631ed664d5afa7bc0a).
The period implication is H1 of @brentglasgow’s proposed reduction
(upstream PR #120625).
-/

namespace OeisA054767R1H1Proof

open Polynomial Finset

private def umbral (p : ℕ) (P : Polynomial (ZMod p)) : ZMod p :=
  P.sum fun i c => c * (Nat.bell i : ZMod p)

private lemma umbral_add (p : ℕ) (P Q : Polynomial (ZMod p)) :
    umbral p (P + Q) = umbral p P + umbral p Q := by
  unfold umbral
  exact Polynomial.sum_add_index P Q (fun i c => c * (Nat.bell i : ZMod p)) (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma umbral_sub (p : ℕ) (P Q : Polynomial (ZMod p)) :
    umbral p (P - Q) = umbral p P - umbral p Q := by
  have h := umbral_add p (P - Q) Q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma umbral_zero (p : ℕ) : umbral p 0 = 0 := by
  unfold umbral; simp

private lemma umbral_monomial (p n : ℕ) (c : ZMod p) :
    umbral p (Polynomial.monomial n c) = c * (Nat.bell n : ZMod p) := by
  unfold umbral
  exact Polynomial.sum_monomial_index c (fun i a => a * (Nat.bell i : ZMod p)) (zero_mul _)

private lemma umbral_X_pow (p n : ℕ) :
    umbral p (X ^ n) = (Nat.bell n : ZMod p) := by
  rw [Polynomial.X_pow_eq_monomial, umbral_monomial, one_mul]

private lemma umbral_C_mul (p : ℕ) (c : ZMod p) (P : Polynomial (ZMod p)) :
    umbral p (C c * P) = c * umbral p P := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [mul_add, umbral_add, umbral_add, mul_add, ihP, ihQ]
  | monomial n a =>
    rw [Polynomial.C_mul_monomial, umbral_monomial, umbral_monomial, mul_assoc]

private lemma umbral_comp_X_add_one (p : ℕ) (P : Polynomial (ZMod p)) :
    umbral p (P.comp (X + 1)) = umbral p (X * P) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [Polynomial.add_comp, mul_add, umbral_add, umbral_add, ihP, ihQ]
  | monomial n c =>
    have hmon : Polynomial.monomial n c = C c * X ^ n := by
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [mul_left_comm, umbral_C_mul, umbral_C_mul]
    congr 1
    rw [add_pow, ← pow_succ', umbral_X_pow]
    have hsum : umbral p (∑ m ∈ range (n + 1), X ^ m * 1 ^ (n - m) * (n.choose m : Polynomial (ZMod p))) =
        ∑ m ∈ range (n + 1), umbral p (C (n.choose m : ZMod p) * X ^ m) := by
      have hlin : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (ZMod p)),
          umbral p (∑ m ∈ s, f m) = ∑ m ∈ s, umbral p (f m) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [umbral_zero]
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, umbral_add, ih]
      rw [hlin]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [mul_comm]
    rw [hsum]
    have hterms : ∑ m ∈ range (n + 1), umbral p (C (n.choose m : ZMod p) * X ^ m) =
        ∑ m ∈ range (n + 1), ((n.choose m * Nat.bell m : ℕ) : ZMod p) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [umbral_C_mul, umbral_X_pow, Nat.cast_mul]
    rw [hterms, ← Nat.cast_sum]
    congr 1
    rw [Nat.bell_succ, show Finset.Iic n = Finset.range (n + 1) by ext x; simp]
    rw [← Finset.sum_range_reflect (fun m => n.choose m * Nat.bell m) (n + 1)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hsub : n + 1 - 1 - m = n - m := by omega
    rw [hsub, Nat.choose_symm (by omega : m ≤ n)]

private lemma umbral_falling_mul (p : ℕ) :
    ∀ (k : ℕ) (P : Polynomial (ZMod p)),
      umbral p ((∏ j ∈ range k, (X - C (j : ZMod p))) * P) =
        umbral p (P.comp (X + C (k : ZMod p))) := by
  intro k
  induction k with
  | zero =>
    intro P
    simp
  | succ k ih =>
    intro P
    rw [Finset.prod_range_succ, mul_assoc]
    have hstep := ih ((X - C (k : ZMod p)) * P)
    rw [hstep, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hcancel : (X + C (k : ZMod p) - C (k : ZMod p)) = X := by ring
    rw [hcancel, ← umbral_comp_X_add_one, Polynomial.comp_assoc]
    have hcomp : (X + C (k : ZMod p)).comp (X + 1) = X + C ((k + 1 : ℕ) : ZMod p) := by
      simp [Polynomial.add_comp, Polynomial.X_comp, add_assoc, add_comm]
    rw [hcomp]

private lemma prod_X_sub_eq_X_pow_sub_X {p : ℕ} (hp : p.Prime) :
    ∏ j ∈ range p, (X - C (j : ZMod p)) = X ^ p - X := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∏ j ∈ range p, (X - C (j : ZMod p)) = ∏ a : ZMod p, (X - C a) := by
    refine Finset.prod_nbij' (fun j => (j : ZMod p)) (fun a => a.val) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
    · intro j hj; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
    · intro a _; exact ZMod.natCast_zmod_val a
    · intro _ _; rfl
  rw [h1]
  have hdvd : (∏ a : ZMod p, (X - C a)) ∣ X ^ p - X := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
    · intro a _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_pow, eval_X, ZMod.pow_card,
        sub_self]
  have hmon1 : (∏ a : ZMod p, (X - C a)).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hmon2 : (X ^ p - X : Polynomial (ZMod p)).Monic := by
    have hlt : (X : Polynomial (ZMod p)).degree < (X ^ p : Polynomial (ZMod p)).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact_mod_cast hp.one_lt
    exact (Polynomial.monic_X_pow p).sub_of_left hlt
  have hdeg1 : (∏ a : ZMod p, (X - C a)).natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp [ZMod.card p]
  have hdeg2 : (X ^ p - X : Polynomial (ZMod p)).natDegree ≤ p := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le p) ?_)
    rw [Polynomial.natDegree_X]; exact hp.one_le
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon1 hmon2 hdvd (by omega)).symm

private lemma umbral_touchard_mul {p : ℕ} (hp : p.Prime) (P : Polynomial (ZMod p)) :
    umbral p ((X ^ p - X - 1) * P) = 0 := by
  have h := umbral_falling_mul p p P
  rw [prod_X_sub_eq_X_pow_sub_X hp] at h
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  rw [hp0, map_zero, add_zero, Polynomial.comp_X] at h
  have hsub : (X ^ p - X - 1) * P = (X ^ p - X) * P - P := by ring
  rw [hsub, umbral_sub, h, sub_self]


private theorem umbral_period_iff {p m : ℕ} (h : 0 < m) :
    m ∈ OMA.S_oeis_a054767.positiveBellPeriods p ↔
      ∀ P : Polynomial (ZMod p), umbral p ((X ^ m - 1) * P) = 0 := by
  constructor
  · intro hm P
    induction P using Polynomial.induction_on' with
    | add A B hA hB => rw [mul_add, umbral_add, hA, hB, add_zero]
    | monomial n c =>
      have hn : (Nat.bell (n + m) : ZMod p) = (Nat.bell n : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hm.2 n)
      have hmono : (X ^ m - 1) * monomial n c =
          C c * (X ^ (n + m) - X ^ n) := by
        rw [← C_mul_X_pow_eq_monomial, pow_add]
        ring
      rw [hmono, umbral_C_mul, umbral_sub, umbral_X_pow, umbral_X_pow, hn,
        sub_self, mul_zero]
  · intro hz
    refine ⟨h, fun n => ?_⟩
    have H := hz (X ^ n)
    have hmul : (X ^ m - 1) * (X ^ n : Polynomial (ZMod p)) =
        X ^ (n + m) - X ^ n := by
      rw [pow_add]
      ring
    rw [hmul, umbral_sub, umbral_X_pow, umbral_X_pow] at H
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mp (sub_eq_zero.mp H)

/-- A positive integer is a Bell period modulo a prime exactly when its power minus one
is divisible by the corresponding Artin–Schreier polynomial. -/
theorem _root_.BellArtinPeriod.positiveBellPeriods_iff_dvd {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) :
    m ∈ OMA.S_oeis_a054767.positiveBellPeriods p ↔
      (X ^ p - X - 1 : Polynomial (ZMod p)) ∣ X ^ m - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [umbral_period_iff hm]
  constructor
  · intro h
    have hirr : Irreducible (X ^ p - X - 1 : Polynomial (ZMod p)) :=
      BellArtinPeriod.irreducible_artinSchreier hp
    rcases hirr.isCoprime_or_dvd (X ^ m - 1) with ⟨A, B, hAB⟩ | hdiv
    · have h1 : umbral p 1 = 1 := by
        simpa using umbral_X_pow p 0
      have h0 := congrArg (umbral p) hAB
      rw [umbral_add, mul_comm A _, mul_comm B _, umbral_touchard_mul hp,
        h, zero_add, h1] at h0
      exact (zero_ne_one h0).elim
    · exact hdiv
  · rintro ⟨Q, hQ⟩ P
    rw [hQ, mul_assoc]
    exact umbral_touchard_mul hp (Q * P)


private theorem bell_frobenius_recurrence {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.bell (n + p) : ZMod p) = (Nat.bell (n + 1) : ZMod p) + (Nat.bell n : ZMod p) := by
  have H := umbral_touchard_mul hp (X ^ n)
  have he : (X ^ p - X - 1) * (X ^ n : Polynomial (ZMod p)) =
      X ^ (n + p) - X ^ (n + 1) - X ^ n := by
    rw [pow_add _ n p, pow_add _ n 1, pow_one]
    ring
  rw [he, umbral_sub, umbral_sub, umbral_X_pow, umbral_X_pow, umbral_X_pow] at H
  exact eq_add_of_sub_eq' (sub_eq_zero.mp H)

/-- It suffices to check p consecutive Bell numbers to certify a positive period modulo p. -/
theorem _root_.BellArtinPeriod.positiveBellPeriods_iff_first_p {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) :
    m ∈ OMA.S_oeis_a054767.positiveBellPeriods p ↔
      ∀ n < p, (n + m).bell % p = n.bell % p := by
  refine ⟨fun h n _ => h.2 n, fun h => ⟨hm, fun n => ?_⟩⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < p
    · exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr (h n hn)
    · let j := n - p
      have hnp : j + p = n := by dsimp [j]; omega
      have hj : j < n := by have := hp.pos; omega
      have hj1 : j + 1 < n := by have := hp.one_lt; omega
      have h1 := bell_frobenius_recurrence hp (j + m)
      have h2 := bell_frobenius_recurrence hp j
      rw [show j + m + p = n + m by omega, show j + m + 1 = j + 1 + m by omega,
        ih (j + 1) hj1, ih j hj, ← h2, hnp] at h1
      exact h1

end OeisA054767R1H1Proof

/-- The divisibility implication for positive Bell periods modulo a prime. -/
theorem BellArtinPeriod.period_dvd {p : ℕ} (hp : p.Prime) {m : ℕ}
    (hm : m ∈ OMA.S_oeis_a054767.positiveBellPeriods p) :
    (Polynomial.X ^ p - Polynomial.X - 1 : Polynomial (ZMod p)) ∣ Polynomial.X ^ m - 1 :=
  (BellArtinPeriod.positiveBellPeriods_iff_dvd hp hm.1).mp hm

#print axioms BellArtinPeriod.positiveBellPeriods_iff_dvd
#print axioms BellArtinPeriod.period_dvd

#print axioms BellArtinPeriod.positiveBellPeriods_iff_first_p
