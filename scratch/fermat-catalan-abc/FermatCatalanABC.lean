import FormalConjectures.Wikipedia.ABC
import FormalConjectures.Wikipedia.FermatCatalanConjecture
import Mathlib

/-! The finite-exceptions abc statement at one fixed exponent implies
value-triplet finiteness for Fermat–Catalan. -/

namespace OMA.FermatCatalanABC

open scoped BigOperators

private theorem inv_le {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    (1 : ℝ) / y ≤ 1 / x :=
  one_div_le_one_div_of_le (by exact_mod_cast hx) (by exact_mod_cast hxy)

private theorem ordered_hyperbolic_gap {x y z : ℕ}
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : (1 : ℝ)/x + 1/y + 1/z < 1) :
    (1 : ℝ)/x + 1/y + 1/z ≤ 41/42 := by
  have hz : (0 : ℝ) < 1 / z := by
    have hz' : 0 < z := by omega
    positivity
  have hy : (0 : ℝ) < 1 / y := by
    have hy' : 0 < y := by omega
    positivity
  have hx2 : 2 ≤ x := by
    by_contra! hsmall
    have : x = 1 := by omega
    subst x
    simp only [one_div] at h hy hz
    norm_num only [Nat.cast_one,inv_one] at h
    linarith
  by_cases hx3 : 3 ≤ x
  · have hz4 : 4 ≤ z := by
      by_contra! hz4
      have ex : x=3 := by omega
      have ey : y=3 := by omega
      have ez : z=3 := by omega
      norm_num [ex,ey,ez] at h
    have bx := inv_le (show 0 < 3 by decide) hx3
    have by' := inv_le (show 0 < 3 by decide) (show 3 ≤ y by omega)
    have bz := inv_le (show 0 < 4 by decide) hz4
    norm_num at bx by' bz ⊢
    linarith
  · have ex : x=2 := by omega
    subst x
    have hy3 : 3 ≤ y := by
      by_contra! hy3
      have ey : y=2 := by omega
      subst y
      norm_num at h hz
      linarith
    by_cases ey : y=3
    · subst y
      have hz7 : 7 ≤ z := by
        by_contra! hz7
        have bz := inv_le (show 0 < z by omega) (show z ≤ 6 by omega)
        norm_num at bz h
        linarith
      have bz := inv_le (show 0 < 7 by decide) hz7
      norm_num at bz ⊢
      linarith
    · have hy4 : 4 ≤ y := by omega
      have hz5 : 5 ≤ z := by
        by_contra! hz5
        have ey : y=4 := by omega
        have ez : z=4 := by omega
        norm_num [ey,ez] at h
      have by' := inv_le (show 0 < 4 by decide) hy4
      have bz := inv_le (show 0 < 5 by decide) hz5
      norm_num at by' bz ⊢
      linarith

/-- The maximal hyperbolic reciprocal sum of three positive integer exponents
is attained at the signature (2,3,7). -/
theorem hyperbolic_gap {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : (1 : ℝ)/x + 1/y + 1/z < 1) :
    (1 : ℝ)/x + 1/y + 1/z ≤ 41/42 := by
  rcases le_total x y with hxy|hyx
  · rcases le_total y z with hyz|hzy
    · exact ordered_hyperbolic_gap hx hxy hyz h
    · rcases le_total x z with hxz|hzx
      · apply le_trans _ (ordered_hyperbolic_gap hx hxz hzy (by linarith : 1/(x:ℝ)+1/z+1/y < 1))
        linarith
      · apply le_trans _ (ordered_hyperbolic_gap hz hzx hxy (by linarith : 1/(z:ℝ)+1/x+1/y < 1))
        linarith
  · rcases le_total x z with hxz|hzx
    · apply le_trans _ (ordered_hyperbolic_gap hy hyx hxz (by linarith : 1/(y:ℝ)+1/x+1/z < 1))
      linarith
    · rcases le_total y z with hyz|hzy
      · apply le_trans _ (ordered_hyperbolic_gap hy hyz hzx (by linarith : 1/(y:ℝ)+1/z+1/x < 1))
        linarith
      · apply le_trans _ (ordered_hyperbolic_gap hz hzy hyx (by linarith : 1/(z:ℝ)+1/y+1/x < 1))
        linarith

private theorem radical_power_triple_le {a b c p q r : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hp : 0<p) (hq : 0<q) (hr : 0<r) :
    ABC.radical (a^p*b^q*c^r) ≤ a*b*c := by
  have same : (a^p*b^q*c^r).primeFactors = (a*b*c).primeFactors := by
    simp [Nat.primeFactors_mul, Nat.primeFactors_pow, ha.ne', hb.ne', hc.ne',
      hp.ne', hq.ne', hr.ne']
  unfold ABC.radical
  rw [same]
  exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)

private theorem pairwise_of_coprime_sum {a b c : ℕ} (hsum : a+b=c) (hab : a.Coprime b) :
    ({a,b,c} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : a.Coprime c := by
    rw [←hsum,add_comm]
    exact Nat.coprime_add_self_right.mpr hab
  have hbc : b.Coprime c := by
    rw [←hsum]
    exact Nat.coprime_add_self_right.mpr hab.symm
  rw [Set.pairwise_insert,Set.pairwise_insert]
  refine ⟨⟨by simp, ?_⟩, ?_⟩
  · intro j hj _
    have : j=c := Set.mem_singleton_iff.mp hj
    subst j
    exact ⟨hbc,hbc.symm⟩
  · intro j hj _
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hj
    rcases hj with rfl|rfl
    · exact ⟨hab,hab.symm⟩
    · exact ⟨hac,hac.symm⟩

private theorem root_le {a p : ℕ} {C : ℝ} (hp : 0 < p) (h : (a : ℝ)^p ≤ C) :
    (a : ℝ) ≤ C ^ (1 / (p : ℝ)) := by
  have h₀ : (0 : ℝ) ≤ (a : ℝ)^p := by positivity
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hle := Real.rpow_le_rpow h₀ h (by positivity : 0 ≤ (1 : ℝ)/p)
  simpa [one_div,Real.pow_rpow_inv_natCast (show (0:ℝ) ≤ a by positivity) hp.ne'] using hle

private theorem root_lt {a p : ℕ} {C : ℝ} (hp : 0 < p) (h : (a : ℝ)^p < C) :
    (a : ℝ) < C ^ (1 / (p : ℝ)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hlt := Real.rpow_lt_rpow (by positivity : 0 ≤ (a:ℝ)^p) h
    (by positivity : 0 < (1 : ℝ)/p)
  simpa [one_div,Real.pow_rpow_inv_natCast (show (0:ℝ) ≤ a by positivity) hp.ne'] using hlt

private theorem high_quality_of_power_triple {a b c p q r : ℕ} {ε : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hsum : a^p+b^q=c^r) (hε : 0 ≤ ε)
    (hgap : ((1 : ℝ)/p+1/q+1/r)*(1+ε) ≤ 1) :
    (ABC.radical (a^p*b^q*c^r) : ℝ)^(1+ε) < (c^r : ℕ) := by
  let C : ℝ := ((c^r : ℕ) : ℝ)
  have hc' : (0:ℝ)<C := by positivity
  have ha' : a^p < c^r := by
    have := pow_pos hb q
    omega
  have hb' : b^q ≤ c^r := by omega
  have hone : 1 ≤ C := by
    have h : 0 < a^p := pow_pos ha p
    have h' : 0 < b^q := pow_pos hb q
    dsimp [C]
    exact_mod_cast (show 1 ≤ c^r by omega)
  have A : (a : ℝ) < C^(1/(p:ℝ)) := root_lt hp (by dsimp [C]; exact_mod_cast ha')
  have B : (b : ℝ) ≤ C^(1/(q:ℝ)) := root_le hq (by dsimp [C]; exact_mod_cast hb')
  have D : (c : ℝ) ≤ C^(1/(r:ℝ)) := root_le hr (by simp [C])
  have rad : (ABC.radical (a^p*b^q*c^r) : ℝ) ≤ (a : ℝ)*b*c := by
    exact_mod_cast radical_power_triple_le ha hb hc hp hq hr
  have prod : (a : ℝ)*b*c < C^((1 : ℝ)/p+1/q+1/r) := by
    rw [Real.rpow_add hc',Real.rpow_add hc']
    have bp : (0 : ℝ) < b := by exact_mod_cast hb
    have cp : (0 : ℝ) < c := by exact_mod_cast hc
    refine (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right A bp) cp).trans_le ?_
    gcongr
  calc
    _ < (C^((1 : ℝ)/p+1/q+1/r))^(1+ε) :=
      Real.rpow_lt_rpow (by positivity) (rad.trans_lt prod) (by linarith)
    _ = C^(((1 : ℝ)/p+1/q+1/r)*(1+ε)) := (Real.rpow_mul hc'.le _ _).symm
    _ ≤ C^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hone hgap
    _ = _ := Real.rpow_one C

/-- Triples that exceed the fixed abc quality threshold. -/
def Exceptions (ε : ℝ) : Set (ℕ × ℕ × ℕ) :=
  {(a,b,c) |
    0 < a ∧ 0 < b ∧ 0 < c ∧ ({a,b,c} : Set ℕ).Pairwise Nat.Coprime ∧ a+b=c ∧
      (ABC.radical (a*b*c) : ℝ)^(1+ε) < c}

/-- The finite-exceptions formulation in `ABC.abc`, at a single real exponent. -/
def FiniteABC (ε : ℝ) : Prop := (Exceptions ε).Finite

/-- One instance of abc, with ε = 1/41, implies the exact catalogue
Fermat–Catalan value-triplet finiteness statement. -/
theorem fermatCatalan_of_abc (hABC : FiniteABC (1/41)) :
    type_of% @FermatCatalanConjecture.fermat_catalan := by
  apply hABC.subset
  rintro t ⟨f,hf,rfl⟩
  obtain ⟨pos,pair,hsum,hyper⟩ := hf
  have indices : Finset.Icc (3 : Fin 6) 5 = {3,4,5} := by decide
  have hyper' : (1:ℝ)/f 3+1/f 4+1/f 5 < 1 := by
    simpa [indices,Finset.sum_insert,add_assoc,add_comm,add_left_comm] using hyper
  have bound := hyperbolic_gap (pos 3) (pos 4) (pos 5) hyper'
  have gap : ((1:ℝ)/f 3+1/f 4+1/f 5)*(1+1/41) ≤ 1 := by linarith
  have hcop : (f 0).Coprime (f 1) := pair (by simp) (by simp) (by decide)
  refine ⟨pow_pos (pos 0) _,pow_pos (pos 1) _,pow_pos (pos 2) _,
    pairwise_of_coprime_sum hsum (hcop.pow _ _),hsum,?_⟩
  exact high_quality_of_power_triple (pos 0) (pos 1) (pos 2) (pos 3) (pos 4) (pos 5)
    hsum (by norm_num) gap

private theorem exponent_bound_of_abc {ε : ℝ} (hε : 0 ≤ ε) (hABC : FiniteABC ε)
    (cutoff : ℕ) :
    ∃ P : ℕ, ∀ v e : Fin 3 → ℕ,
      (∀ j, 0 < v j) → (v 0).Coprime (v 1) → v 0 + v 1 = v 2 →
      (∀ j, ∃ a : ℕ, a ^ e j = v j) → (∀ j, 0 < e j) →
      ∀ i, 1 < v i →
        (cutoff < e i → ((1 : ℝ)/e 0+1/e 1+1/e 2)*(1+ε) ≤ 1) → e i ≤ P := by
  let height (v : ℕ × ℕ × ℕ) := v.2.2
  obtain ⟨M,hM⟩ : BddAbove (height '' Exceptions ε) := (hABC.image height).bddAbove
  refine ⟨max cutoff M, ?_⟩
  intro v e positive cop eq roots ep i nonunit gap
  by_cases small : e i ≤ cutoff
  · exact small.trans (le_max_left _ _)
  have large := Nat.lt_of_not_ge small
  choose a ha using roots
  have apos (j : Fin 3) : 0 < a j := by
    by_contra! hz
    have H := ha j
    rw [show a j=0 by omega,zero_pow (ep j).ne'] at H
    exact (positive j).ne' H.symm
  have eqpow : a 0^e 0+a 1^e 1=a 2^e 2 := by simpa only [ha] using eq
  have quality := high_quality_of_power_triple (apos 0) (apos 1) (apos 2)
    (ep 0) (ep 1) (ep 2) eqpow hε (gap large)
  have membership : (v 0,v 1,v 2) ∈ Exceptions ε :=
    ⟨positive 0,positive 1,positive 2,pairwise_of_coprime_sum eq cop,eq,
      by simpa only [ha] using quality⟩
  have upper : v 2 ≤ M := hM ⟨(v 0,v 1,v 2),membership,rfl⟩
  have base : 2 ≤ a i := by
    by_contra! hsmall
    have H := ha i
    rw [show a i=1 by have := apos i; omega,one_pow] at H
    omega
  have exp_le_val : e i ≤ v i := by
    calc
      _ ≤ 2^e i := Nat.lt_two_pow_self.le
      _ ≤ a i^e i := Nat.pow_le_pow_left base _
      _ = _ := ha i
  have val_le_height : v i ≤ v 2 := by
    have enum (j : Fin 3) : j=0 ∨ j=1 ∨ j=2 := by decide +revert
    rcases enum i with rfl|rfl|rfl <;> omega
  exact exp_le_val.trans (val_le_height.trans (upper.trans (le_max_right _ _)))

private theorem cutoff_from_gap {ε b : ℝ} (hε : 0 ≤ ε) (hb : b*(1+ε) < 1) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ e : ℕ, K < e → (1:ℝ)/e+b ≤ 1/(1+ε) := by
  let d : ℝ := 1/(1+ε) - b
  have pos : 0 < 1+ε := by linarith
  have hd : 0 < d := sub_pos.mpr ((lt_div_iff₀ pos).mpr hb)
  obtain ⟨K,hK⟩ := exists_nat_gt (1/d)
  refine ⟨K+2,by omega,?_⟩
  intro e large
  have hmod : 1/d < (e : ℝ) :=
    hK.trans (by exact_mod_cast (show K < e by omega))
  have he : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have special : (1:ℝ)/e < d :=
    (div_lt_iff₀ he).mpr (by simpa [mul_comm] using (div_lt_iff₀ hd).mp hmod)
  dsimp [d] at special
  linarith

private theorem fin3_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by decide +revert

/-- A single abc instance at any ε below 1/2 implies the odd-prime
exponent bound in the catalogue's R1.H3. -/
theorem h3_of_abc {ε : ℝ} (hε : 0 ≤ ε) (smallε : ε < 1/2) (hABC : FiniteABC ε) :
    ∃ P : ℕ, ∀ v e : Fin 3 → ℕ,
      (∀ j, 0 < v j) → (v 0).Coprime (v 1) → v 0 + v 1 = v 2 →
      (∀ j, ∃ a : ℕ, a ^ e j = v j) → (∀ j, (e j).Prime ∧ 3 ≤ e j) →
      ∀ i, 1 < v i → e i ≤ P := by
  obtain ⟨K,_,small⟩ := cutoff_from_gap hε (b:=2/3) (by linarith)
  obtain ⟨P,hP⟩ := exponent_bound_of_abc hε hABC K
  refine ⟨P,?_⟩
  intro v e positive cop eq roots ep i nonunit
  apply hP v e positive cop eq roots (fun j => (show 0<3 by decide).trans_le (ep j).2) i nonunit
  intro large
  have special := small (e i) large
  have regular (j : Fin 3) : (1:ℝ)/e j ≤ 1/3 := inv_le (show 0<3 by decide) (ep j).2
  have total : (1:ℝ)/e 0+1/e 1+1/e 2 ≤ 1/(1+ε) := by
    rcases fin3_cases i with rfl|rfl|rfl <;> linarith [regular 0,regular 1,regular 2]
  exact (le_div_iff₀ (by linarith : 0<1+ε)).mp total

/-- A single abc instance at any ε below 1/5 implies the exponent
bound with exactly one square in the catalogue's R1.H2. -/
theorem h2_of_abc {ε : ℝ} (hε : 0 ≤ ε) (smallε : ε < 1/5) (hABC : FiniteABC ε) :
    ∃ P : ℕ, ∀ v e : Fin 3 → ℕ,
      (∀ j, 0 < v j) → (v 0).Coprime (v 1) → v 0 + v 1 = v 2 →
      (∀ j, ∃ a : ℕ, a ^ e j = v j) → (∀ j, (e j).Prime ∨ e j = 4) →
      (∃! j, e j=2) → ∀ i, 1 < v i → e i ≤ P := by
  obtain ⟨K,hK,small⟩ := cutoff_from_gap hε (b:=5/6) (by linarith)
  obtain ⟨P,hP⟩ := exponent_bound_of_abc hε hABC K
  refine ⟨P,?_⟩
  intro v e positive cop eq roots ep ⟨j,hj,hunique⟩ i nonunit
  have e2 (l : Fin 3) : 2 ≤ e l := by
    rcases ep l with hp|hp
    · exact hp.two_le
    · omega
  apply hP v e positive cop eq roots (fun l => (show 0<2 by decide).trans_le (e2 l)) i nonunit
  intro large
  have diff : i ≠ j := by
    rintro rfl
    omega
  have special := small (e i) large
  have square : (1:ℝ)/e j = 1/2 := by rw [hj]; norm_num
  have third (l : Fin 3) (hl : l ≠ j) : (1:ℝ)/e l ≤ 1/3 := by
    apply inv_le (show 0<3 by decide)
    have hne : e l ≠ 2 := fun h => hl (hunique l h)
    have := e2 l
    omega
  have total : (1:ℝ)/e 0+1/e 1+1/e 2 ≤ 1/(1+ε) := by
    rcases fin3_cases i with rfl|rfl|rfl <;> rcases fin3_cases j with rfl|rfl|rfl
    · exact (diff rfl).elim
    · linarith only [square,special,third 2 (by decide)]
    · linarith only [square,special,third 1 (by decide)]
    · linarith only [square,special,third 2 (by decide)]
    · exact (diff rfl).elim
    · linarith only [square,special,third 0 (by decide)]
    · linarith only [square,special,third 1 (by decide)]
    · linarith only [square,special,third 0 (by decide)]
    · exact (diff rfl).elim
  exact (le_div_iff₀ (by linarith : 0<1+ε)).mp total

end OMA.FermatCatalanABC

#print axioms OMA.FermatCatalanABC.hyperbolic_gap
#print axioms OMA.FermatCatalanABC.high_quality_of_power_triple
#print axioms OMA.FermatCatalanABC.fermatCatalan_of_abc
#print axioms OMA.FermatCatalanABC.h3_of_abc
#print axioms OMA.FermatCatalanABC.h2_of_abc
