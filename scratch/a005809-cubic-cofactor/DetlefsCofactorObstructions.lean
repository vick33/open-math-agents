import Mathlib

/-!
Jacobsthal's cubic congruence via paired nonmultiples of p
in each factorial block. The finite-field inverse-power sum below
is reused from @fullstackzach’s merged A005809.R1.H1 proof (PR #72146).
-/

namespace JacobsthalScaling
open Finset
open scoped Nat

private lemma zmod_isUnit_natCast {M a : ℕ} (ha : a.Coprime M) : IsUnit (a : ZMod M) :=
  ⟨ZMod.unitOfCoprime a ha, rfl⟩

private lemma zmod_mul_ringInverse {M a : ℕ} (ha : a.Coprime M) :
    (a : ZMod M) * Ring.inverse (a : ZMod M) = 1 :=
  Ring.mul_inverse_cancel _ (zmod_isUnit_natCast ha)


private lemma sum_inv_pow_eq_zero_zmod {p m : ℕ} (hp : p.Prime) (hm1 : 1 ≤ m)
    (h2m : ¬ p ∣ 2 ^ m - 1) (hp2 : 2 < p) :
    ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ m = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hfull : ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ m = ∑ x : ZMod p, (x⁻¹) ^ m := by
    have hz : (0 : ZMod p)⁻¹ ^ m = 0 := by simp [zero_pow (by omega : m ≠ 0)]
    have hbij : ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ m = ∑ x ∈ univ.erase (0 : ZMod p), (x⁻¹) ^ m := by
      refine sum_bij (fun k _ => (k : ZMod p)) (fun k hk => ?_)
        (fun a ha b hb hab => by
          rw [mem_Ico] at ha hb
          have : a % p = b % p := by
            have ha' : ((a : ZMod p)).val = ((b : ZMod p)).val := congrArg ZMod.val hab
            simpa [ZMod.val_natCast] using ha'
          rwa [Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at this)
        (fun x hx => by
          rw [mem_erase] at hx
          have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 => hx.1 (by
            have := congrArg (Nat.cast : ℕ → ZMod p) h0
            simpa using this)
          exact ⟨x.val, mem_Ico.mpr ⟨hpos, ZMod.val_lt x⟩, by simp⟩)
        (fun _ _ => rfl)
      rw [mem_Ico] at hk
      rw [mem_erase]
      refine ⟨?_, mem_univ _⟩
      intro hz0
      rw [ZMod.natCast_eq_zero_iff] at hz0
      exact absurd (Nat.le_of_dvd hk.1 hz0) (by omega)
    rw [hbij, ← add_sum_erase univ (fun x : ZMod p => (x⁻¹) ^ m) (mem_univ (0 : ZMod p)), hz, zero_add]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
  let e := Equiv.mulLeft₀ (2 : ZMod p) h2ne
  have hperm : ∑ x : ZMod p, (x⁻¹) ^ m = ∑ x : ZMod p, ((2 * x)⁻¹) ^ m :=
    (Fintype.sum_equiv e (fun x => ((e x)⁻¹) ^ m) (fun x => (x⁻¹) ^ m) (fun _ => rfl)).symm
  have hmul : ∑ x : ZMod p, ((2 * x)⁻¹) ^ m =
      ((2 : ZMod p)⁻¹) ^ m * ∑ x : ZMod p, (x⁻¹) ^ m := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_inv_rev, mul_pow, mul_comm ((2 : ZMod p)⁻¹ ^ m)]
  have hfact : (((2 : ZMod p)⁻¹) ^ m - 1) * ∑ x : ZMod p, (x⁻¹) ^ m = 0 := by
    have h1 := hperm.trans hmul
    linear_combination -h1
  have hne1 : ((2 : ZMod p)⁻¹) ^ m - 1 ≠ 0 := by
    intro h
    have hpow : (2 : ZMod p) ^ m = 1 := by
      have hh : ((2 : ZMod p)⁻¹) ^ m = 1 := sub_eq_zero.mp h
      calc (2 : ZMod p) ^ m = (2 : ZMod p) ^ m * (((2 : ZMod p)⁻¹) ^ m) := by rw [hh, mul_one]
        _ = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ m := by rw [← mul_pow]
        _ = 1 := by rw [mul_inv_cancel₀ h2ne, one_pow]
    have h2dvd : p ∣ 2 ^ m - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have h1le : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]
    exact h2m h2dvd
  rw [hfull]
  exact (mul_eq_zero.mp hfact).resolve_left hne1


private theorem pair_flip_mem {p i : ℕ} (hi : i ∈ Ico 1 p) : p - i ∈ Ico 1 p := by
  rw [mem_Ico] at hi ⊢
  omega

private theorem product_flip {R : Type*} [CommMonoid R] (p : ℕ) (f : ℕ → R) :
    ∏ i ∈ Ico 1 p, f (p - i) = ∏ i ∈ Ico 1 p, f i := by
  refine prod_bij (fun i _ => p - i) (fun _ hi => pair_flip_mem hi) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb he
    rw [mem_Ico] at ha hb
    omega
  · intro b hb
    refine ⟨p-b, pair_flip_mem hb, ?_⟩
    rw [mem_Ico] at hb
    omega

private theorem prod_one_add_square_zero {R : Type*} [CommRing R] {ι : Type*}
    (S : Finset ι) (u : ι → R) {v : R} (hv : v ^ 2 = 0) :
    ∏ i ∈ S, (1 + v * u i) = 1 + v * ∑ i ∈ S, u i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi, ih]
    linear_combination u i * (∑ j ∈ S, u j) * hv

private theorem cast_unit_of_prime_not_dvd {p k n : ℕ} (hp : p.Prime)
    (hk : ¬ p ∣ k) : IsUnit (k : ZMod (p ^ n)) :=
  zmod_isUnit_natCast ((hp.coprime_iff_not_dvd.mpr hk).symm.pow_right n)

private theorem pair_block_congruence {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (j : ℕ) :
    ∏ i ∈ Ico 1 p, ((j * p + i : ℕ) : ZMod (p ^ 3)) =
      ∏ i ∈ Ico 1 p, (i : ZMod (p ^ 3)) := by
  have : Fact p.Prime := ⟨hp⟩
  let R := ZMod (p ^ 3)
  let t : R := p
  let B (r : ℕ) : R := ∏ i ∈ Ico 1 p, ((r * p + i : ℕ) : R)
  let a (i : ℕ) : R := (i : R) * ((p-i : ℕ) : R)
  let u (i : ℕ) : R := Ring.inverse (a i)
  let v : R := (j : R) * ((j : R) + 1) * t ^ 2
  have hnil : t ^ 3 = 0 := by
    change ((p : ℕ) : ZMod (p ^ 3)) ^ 3 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hv : v ^ 2 = 0 := by
    dsimp [v]
    linear_combination ((j : R) ^ 2 * ((j : R) + 1) ^ 2 * t) * hnil
  have hi {i : ℕ} (hi : i ∈ Ico 1 p) : ¬ p ∣ i := by
    rw [mem_Ico] at hi
    exact Nat.not_dvd_of_pos_of_lt hi.1 hi.2
  have hau (i : ℕ) (h : i ∈ Ico 1 p) : IsUnit (a i) :=
    (cast_unit_of_prime_not_dvd hp (hi h)).mul
      (cast_unit_of_prime_not_dvd hp (hi (pair_flip_mem h)))
  have hu (i : ℕ) (h : i ∈ Ico 1 p) : a i * u i = 1 :=
    Ring.mul_inverse_cancel _ (hau i h)
  let π := ZMod.castHom (dvd_pow_self p (by omega : 3 ≠ 0)) (ZMod p)
  have ht0 : π t = 0 := by simp [t,π]
  have hsum : π (∑ i ∈ Ico 1 p, u i) = 0 := by
    rw [map_sum]
    have hmap (i : ℕ) (h : i ∈ Ico 1 p) :
        π (u i) = -((i : ZMod p)⁻¹) ^ 2 := by
      have ha := congrArg π (hu i h)
      have hi0 : (i : ZMod p) ≠ 0 := fun h0 => hi h ((ZMod.natCast_eq_zero_iff i p).mp h0)
      have hsum' : (i : R) + ((p-i : ℕ) : R) = t := by
        rw [← Nat.cast_add, show i + (p-i) = p by have := (mem_Ico.mp h).2; omega]
      have hflip := congrArg π hsum'
      rw [map_add, map_natCast, map_natCast, ht0] at hflip
      have hneg : ((p-i : ℕ) : ZMod p) = -(i : ZMod p) := eq_neg_of_add_eq_zero_right hflip
      rw [map_mul, map_one, show a i = (i : R) * ((p-i : ℕ) : R) from rfl,
        map_mul, map_natCast, map_natCast, hneg] at ha
      apply mul_left_cancel₀ (mul_ne_zero hi0 (neg_ne_zero.mpr hi0))
      rw [ha]
      field_simp
    rw [sum_congr rfl hmap, sum_neg_distrib]
    have hS := sum_inv_pow_eq_zero_zmod hp (m := 2) (by omega)
      (by norm_num; exact Nat.not_dvd_of_pos_of_lt (by omega) hp3) (by omega)
    rw [hS, neg_zero]
  have hdiv : ∃ c : R, (∑ i ∈ Ico 1 p, u i) = t * c := by
    let x := ∑ i ∈ Ico 1 p, u i
    change π x = 0 at hsum
    have hcast : ((x.val : ℕ) : ZMod p) = 0 := by
      have he := congrArg π (ZMod.natCast_zmod_val x)
      rw [map_natCast, hsum] at he
      exact he
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff x.val p).mp hcast
    refine ⟨k, ?_⟩
    change x = (p : R) * (k : R)
    rw [← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  have hvanish : v * ∑ i ∈ Ico 1 p, u i = 0 := by
    obtain ⟨c, hc⟩ := hdiv
    rw [hc]
    dsimp [v]
    linear_combination ((j : R) * ((j : R) + 1) * c) * hnil
  have hsquare (r : ℕ) :
      B r ^ 2 = ∏ i ∈ Ico 1 p, (((r * p + i : ℕ) : R) * ((r * p + (p-i) : ℕ) : R)) := by
    rw [pow_two]
    calc
      B r * B r = B r * (∏ i ∈ Ico 1 p, ((r * p + (p-i) : ℕ) : R)) :=
        congrArg (B r * ·) (product_flip p (fun i => ((r * p + i : ℕ) : R))).symm
      _ = _ := by rw [show B r = ∏ i ∈ Ico 1 p, ((r * p + i : ℕ) : R) from rfl,
        ← prod_mul_distrib]
  have hkey : B j ^ 2 = B 0 ^ 2 := by
    rw [hsquare, hsquare]
    have hterm (i : ℕ) (h : i ∈ Ico 1 p) :
        ((j*p+i : ℕ) : R) * ((j*p+(p-i) : ℕ) : R) = a i * (1 + v*u i) := by
      have hflip : (i : R) + ((p-i : ℕ) : R) = t := by
        rw [← Nat.cast_add, show i + (p-i) = p by have := (mem_Ico.mp h).2; omega]
      simp only [Nat.cast_add]
      rw [show (((j * p : ℕ) : R)) = (j : R) * t from Nat.cast_mul j p]
      change ((j : R)*t+(i : R))*((j : R)*t+((p-i : ℕ) : R)) = _
      have hq := hu i h
      rw [show a i * (1 + v * u i) = a i + v * (a i * u i) by ring, hq, mul_one]
      dsimp [a, v]
      linear_combination ((j : R) * t) * hflip
    rw [prod_congr rfl hterm, prod_mul_distrib, prod_one_add_square_zero _ _ hv,
      hvanish, add_zero, mul_one]
    simp [a]
  have huB : IsUnit (B j + B 0) := by
    have hmod (r : ℕ) : π (B r) = ∏ i ∈ Ico 1 p, (i : ZMod p) := by
      simp only [B, map_prod]
      exact prod_congr rfl fun i _ => by
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
    have hpro : (∏ i ∈ Ico 1 p, (i : ZMod p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i h => fun h0 => hi h ((ZMod.natCast_eq_zero_iff i p).mp h0)
    have h2 : (2 : ZMod p) ≠ 0 := by
      change ((2 : ℕ) : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hnz : π (B j + B 0) ≠ 0 := by
      rw [map_add, hmod, hmod, ← two_mul]
      exact mul_ne_zero h2 hpro
    let x := B j + B 0
    change π x ≠ 0 at hnz
    have hnot : ¬ p ∣ x.val := by
      intro he
      apply hnz
      have heq := congrArg π (ZMod.natCast_zmod_val x)
      rw [map_natCast, (ZMod.natCast_eq_zero_iff x.val p).mpr he] at heq
      exact heq.symm
    have hux : IsUnit (x.val : R) := cast_unit_of_prime_not_dvd hp hnot
    change IsUnit x
    rw [show ((x.val : ℕ) : R) = x from ZMod.natCast_zmod_val x] at hux
    exact hux
  have hz : (B j - B 0) * (B j + B 0) = 0 := by linear_combination hkey
  have he : B j - B 0 = 0 := huB.mul_right_cancel (hz.trans (zero_mul _).symm)
  simpa only [B, zero_mul, zero_add] using sub_eq_zero.mp he

private def blockProduct (p r : ℕ) : ℕ := ∏ i ∈ Ico 1 p, (r * p + i)

private def unitPart (p n : ℕ) : ℕ := ∏ r ∈ range n, blockProduct p r

private theorem factorial_block {p : ℕ} (hp : 0 < p) (r : ℕ) :
    (r * p + 1).ascFactorial p = blockProduct p r * ((r + 1) * p) := by
  have hps : (p - 1).succ = p := by omega
  calc
    (r * p + 1).ascFactorial p =
        (r * p + 1 + (p - 1)) * (r * p + 1).ascFactorial (p - 1) :=
      hps ▸ Nat.ascFactorial_succ
    _ = _ := by
      rw [show r * p + 1 + (p - 1) = (r + 1) * p by
        rw [Nat.add_mul, one_mul]; omega, mul_comm ((r + 1) * p)]
      congr 1
      rw [Nat.ascFactorial_eq_prod_range]
      unfold blockProduct
      refine prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        rw [mem_range] at hi
        rw [mem_Ico]
        have : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.succ_le_of_lt hp)
        omega
      · intro x _ y _ hxy
        omega
      · intro i hi
        rw [mem_Ico] at hi
        exact ⟨i - 1, mem_range.mpr (by omega), by omega⟩
      · intro i _
        omega

private theorem factorial_remove_p {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (n * p).factorial = p ^ n * n.factorial * unitPart p n := by
  induction n with
  | zero => simp [unitPart]
  | succ n ih =>
    have hunit : unitPart p (n+1) = unitPart p n * blockProduct p n :=
      prod_range_succ _ _
    rw [Nat.succ_mul, ← Nat.factorial_mul_ascFactorial, ih, factorial_block hp,
      hunit, Nat.factorial_succ, pow_succ]
    ring

private theorem cast_unitPart {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (n : ℕ) :
    (unitPart p n : ZMod (p ^ 3)) = (blockProduct p 0 : ZMod (p ^ 3)) ^ n := by
  unfold unitPart
  rw [Nat.cast_prod]
  calc
    _ = ∏ _r ∈ range n, (blockProduct p 0 : ZMod (p ^ 3)) := by
      refine prod_congr rfl fun j _ => ?_
      unfold blockProduct
      simp only [Nat.cast_prod, zero_mul, zero_add]
      exact pair_block_congruence hp hp3 j
    _ = _ := by simp

private theorem blockProduct_unit {p : ℕ} (hp : p.Prime) :
    IsUnit (blockProduct p 0 : ZMod (p ^ 3)) := by
  unfold blockProduct
  simp only [Nat.cast_prod, zero_mul, zero_add]
  have H : ∀ i ∈ Ico 1 p, IsUnit (i : ZMod (p ^ 3)) := by
    intro i hi
    rw [mem_Ico] at hi
    exact cast_unit_of_prime_not_dvd hp (Nat.not_dvd_of_pos_of_lt hi.1 hi.2)
  have hunit (S : Finset ℕ) (hS : ∀ i ∈ S, IsUnit (i : ZMod (p ^ 3))) :
      IsUnit (∏ i ∈ S, (i : ZMod (p ^ 3))) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [prod_insert ha]
      exact (hS a (mem_insert_self _ _)).mul (ih fun i hi => hS i (mem_insert_of_mem hi))
  exact hunit _ H

private theorem factorial_choose_cancel {p a b : ℕ} (hp : 0 < p) (hab : b ≤ a) :
    (a*p).choose (b*p) * (unitPart p b * unitPart p (a-b)) =
      a.choose b * unitPart p a := by
  let c := a - b
  have ha : b + c = a := by omega
  have hsmall : a.choose b * b.factorial * c.factorial = a.factorial := Nat.choose_mul_factorial_mul_factorial hab
  have hlarge : (a*p).choose (b*p) * (b*p).factorial * (c*p).factorial = (a*p).factorial := by
    rw [show c*p = a*p - b*p by dsimp [c]; exact Nat.sub_mul _ _ _]
    exact Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right _ hab)
  rw [factorial_remove_p hp b, factorial_remove_p hp c,
      factorial_remove_p hp a, ← hsmall, ← ha, pow_add] at hlarge
  -- Cancel the common p-powers and the two small factorials over ℕ before reducing.
  have H : (b.factorial * c.factorial * (p ^ b * p ^ c)) *
      ((a*p).choose (b*p) * (unitPart p b * unitPart p c)) =
      (b.factorial * c.factorial * (p ^ b * p ^ c)) * (a.choose b * unitPart p a) := by
    rw [← ha]
    calc
      _ = ((b+c)*p).choose (b*p) * (p ^ b * b.factorial * unitPart p b) *
          (p ^ c * c.factorial * unitPart p c) := by ring
      _ = (p ^ b * p ^ c) * ((b+c).choose b * b.factorial * c.factorial) * unitPart p (b+c) := by
        exact hlarge
      _ = _ := by ring
  exact Nat.eq_of_mul_eq_mul_left (by have := hp; positivity) H

/-- Jacobsthal's cubic congruence for scaled binomial coefficients. -/
theorem choose_scaled_mod_prime_cube {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (a b : ℕ) :
    (Nat.choose (a * p) (b * p)) ≡ Nat.choose a b [MOD p ^ 3] := by
  by_cases hab : b ≤ a
  swap
  · rw [Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hab) hp.pos),
      Nat.choose_eq_zero_of_lt (lt_of_not_ge hab)]
  let c := a - b
  have ha : b + c = a := by omega
  have heq := factorial_choose_cancel hp.pos hab
  have heqR : (((a*p).choose (b*p) : ℕ) : ZMod (p ^ 3)) *
      ((unitPart p b : ZMod (p ^ 3)) * (unitPart p c : ZMod (p ^ 3))) =
      (a.choose b : ZMod (p ^ 3)) * (unitPart p a : ZMod (p ^ 3)) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, heq]
  rw [cast_unitPart hp hp3, cast_unitPart hp hp3, cast_unitPart hp hp3, ← pow_add, ha] at heqR
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (((blockProduct_unit hp).pow a).mul_right_cancel heqR)

#print axioms choose_scaled_mod_prime_cube

/-- Repeated stripping of powers of the same prime preserves the residue modulo p³. -/
theorem choose_scaled_pow_mod_prime_cube {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (e a b : ℕ) :
    Nat.choose (a * p ^ e) (b * p ^ e) ≡ Nat.choose a b [MOD p ^ 3] := by
  induction e with
  | zero => simp [Nat.ModEq]
  | succ e ih =>
    rw [show p ^ (e+1) = p ^ e * p from pow_succ p e]
    calc
      _ ≡ Nat.choose (a * p ^ e) (b * p ^ e) [MOD p ^ 3] := by
        simpa only [← Nat.mul_assoc] using choose_scaled_mod_prime_cube hp hp3 (a * p ^ e) (b * p ^ e)
      _ ≡ _ [MOD p ^ 3] := ih

/-- A necessary condition on the cofactor after removing a positive power of p. -/
theorem cofactor_congruence {n p r e : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hn : n = r * p ^ (e + 1)) (h : Nat.choose (3 * n) n ≡ 3 [MOD n ^ 3]) :
    Nat.choose (3 * r) r ≡ 3 [MOD p ^ 3] := by
  have hd : p ∣ n := by
    rw [hn, pow_succ, ← Nat.mul_assoc]
    exact dvd_mul_left p _
  have hscale := choose_scaled_pow_mod_prime_cube hp hp3 (e + 1) (3 * r) r
  rw [Nat.mul_assoc, ← hn] at hscale
  exact hscale.symm.trans (h.of_dvd (pow_dvd_pow_of_dvd hd 3))

/-- The cofactor condition rules out any candidate whose residue is too small. -/
theorem not_congruent_of_small_cofactor {n p r e : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hn : n = r * p ^ (e + 1)) (hlo : 3 < Nat.choose (3 * r) r)
    (hhi : Nat.choose (3 * r) r < p ^ 3 + 3) :
    ¬ Nat.choose (3 * n) n ≡ 3 [MOD n ^ 3] := by
  intro hh
  have h := (cofactor_congruence hp hp3 hn hh).symm
  have hd := (Nat.modEq_iff_dvd' (Nat.le_of_lt hlo)).mp h
  have hle := Nat.le_of_dvd (by omega : 0 < (3 * r).choose r - 3) hd
  omega

/-- No positive odd-prime power multiplied by 2, 3 or 4 passes the test. -/
theorem not_congruent_for_cofactor_two_three_four {p r e : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hr : r = 2 ∨ r = 3 ∨ r = 4) :
    ¬ Nat.choose (3 * (r * p ^ (e + 1))) (r * p ^ (e + 1)) ≡
      3 [MOD (r * p ^ (e + 1)) ^ 3] := by
  have hr5 : 5 ≤ p := by
    by_contra! h
    have he : p = 4 := by omega
    subst p
    norm_num at hp
  rcases hr with rfl | rfl | rfl
  · apply not_congruent_of_small_cofactor hp hp3 rfl (by decide)
    have hpow : 5 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hr5 _
    rw [show Nat.choose (3 * 2) 2 = 15 by decide]
    omega
  · apply not_congruent_of_small_cofactor hp hp3 rfl (by decide)
    have hpow : 5 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hr5 _
    rw [show Nat.choose (3 * 3) 3 = 84 by decide]
    omega
  · by_cases hp8 : 8 ≤ p
    · apply not_congruent_of_small_cofactor hp hp3 rfl (by decide)
      have hpow : 8 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp8 _
      rw [show Nat.choose (3 * 4) 4 = 495 by decide]
      omega
    · intro h
      have hh := cofactor_congruence hp hp3 rfl h
      interval_cases p <;> revert hh <;> decide

#print axioms choose_scaled_pow_mod_prime_cube
#print axioms cofactor_congruence
#print axioms not_congruent_of_small_cofactor
#print axioms not_congruent_for_cofactor_two_three_four

private theorem unitPart_periodic_append {p M d a : ℕ}
    (hperiod : Function.Periodic (fun j => (blockProduct p j : ZMod M)) d)
    (ha : d ∣ a) (b : ℕ) :
    (unitPart p (a+b) : ZMod M) = (unitPart p a : ZMod M) * (unitPart p b : ZMod M) := by
  let f (j : ℕ) : ZMod M := (blockProduct p j : ZMod M)
  have he : (∏ i ∈ range b, f (a+i)) = ∏ i ∈ range b, f i := by
    refine prod_congr rfl fun i _ => ?_
    obtain ⟨k, rfl⟩ := ha
    have h := hperiod.nat_mul k i
    simpa [f, Nat.cast_id, Nat.mul_comm d k, Nat.add_comm] using h
  simp only [unitPart, Nat.cast_prod]
  change (∏ i ∈ range (a+b), f i) = (∏ i ∈ range a, f i) * (∏ i ∈ range b, f i)
  rw [prod_range_add, he]

private theorem unitPart_isUnit {p M : ℕ}
    (hunit : ∀ j, IsUnit (blockProduct p j : ZMod M)) (n : ℕ) :
    IsUnit (unitPart p n : ZMod M) := by
  induction n with
  | zero => simp [unitPart]
  | succ n ih =>
    rw [show unitPart p (n+1) = unitPart p n * blockProduct p n from prod_range_succ _ _, Nat.cast_mul]
    exact ih.mul (hunit n)

private theorem choose_three_of_periodic_blocks {p M d n : ℕ} (hp : 0 < p)
    (hperiod : Function.Periodic (fun j => (blockProduct p j : ZMod M)) d)
    (hunit : ∀ j, IsUnit (blockProduct p j : ZMod M)) (hdiv : d ∣ n) :
    (3 * (n*p)).choose (n*p) ≡ (3*n).choose n [MOD M] := by
  have h := factorial_choose_cancel (p := p) (a := 3*n) (b := n) hp (by omega)
  rw [show 3*n-n = 2*n by omega, Nat.mul_assoc] at h
  have he : (((3*(n*p)).choose (n*p) : ℕ) : ZMod M) *
      ((unitPart p n : ZMod M) * (unitPart p (2*n) : ZMod M)) =
      ((3*n).choose n : ZMod M) * (unitPart p (3*n) : ZMod M) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, h]
  have hparts : (unitPart p (3*n) : ZMod M) =
      (unitPart p n : ZMod M) * (unitPart p (2*n) : ZMod M) := by
    rw [show 3*n = n+2*n by omega, unitPart_periodic_append hperiod hdiv]
  rw [hparts] at he
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (((unitPart_isUnit hunit n).mul (unitPart_isUnit hunit (2*n))).mul_right_cancel he)

private theorem block_two (j : ℕ) : blockProduct 2 j = j*2+1 := by
  unfold blockProduct
  rw [show Ico 1 2 = {1} by decide, prod_singleton]

private theorem block_three (j : ℕ) : blockProduct 3 j = (j*3+1)*(j*3+2) := by
  unfold blockProduct
  rw [show Ico 1 3 = {1,2} by decide, prod_insert (by decide), prod_singleton]

private theorem choose_three_two_scaled_mod_eight {n : ℕ} (h : 4 ∣ n) :
    (3*(n*2)).choose (n*2) ≡ (3*n).choose n [MOD 8] := by
  refine choose_three_of_periodic_blocks (d := 4) (by decide) ?_ ?_ h
  · intro j
    change (blockProduct 2 (j+4) : ZMod 8) = (blockProduct 2 j : ZMod 8)
    rw [block_two, block_two, ZMod.natCast_eq_natCast_iff]
    change ((j+4)*2+1)%8 = (j*2+1)%8
    omega
  · intro j
    rw [block_two]
    exact cast_unit_of_prime_not_dvd (p := 2) (n := 3) Nat.prime_two (by omega)

private theorem choose_three_three_scaled_mod_243 {n : ℕ} (h : 27 ∣ n) :
    (3*(n*3)).choose (n*3) ≡ (3*n).choose n [MOD 243] := by
  refine choose_three_of_periodic_blocks (d := 27) (by decide) ?_ ?_ h
  · intro j
    change (blockProduct 3 (j+27) : ZMod 243) = (blockProduct 3 j : ZMod 243)
    rw [block_three, block_three,
      show ((j+27)*3+1)*((j+27)*3+2) =
        (j*3+1)*(j*3+2)+243*(2*j+28) by ring,
      Nat.cast_add, Nat.cast_mul 243 (2*j+28), ZMod.natCast_self, zero_mul, add_zero]
  · intro j
    rw [block_three, Nat.cast_mul]
    exact (cast_unit_of_prime_not_dvd (p := 3) (n := 5) Nat.prime_three (by omega)).mul
      (cast_unit_of_prime_not_dvd (p := 3) (n := 5) Nat.prime_three (by omega))

/-- The residue modulo eight rules out every positive power of two. -/
theorem choose_three_at_two_powers {e : ℕ} (he : 0 < e) :
    (3*2^e).choose (2^e) ≡ 7 [MOD 8] := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases h : 2 ≤ e
    · have hdiv : 4 ∣ 2^e := pow_dvd_pow 2 h
      rw [pow_succ]
      exact (choose_three_two_scaled_mod_eight hdiv).trans (ih (by omega))
    · interval_cases e <;> decide

/-- All composite powers of 3 have residue 84 modulo 243. -/
theorem choose_three_at_composite_three_powers {e : ℕ} (he : 2 ≤ e) :
    (3*3^e).choose (3^e) ≡ 84 [MOD 243] := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases h : 3 ≤ e
    · have hdiv : 27 ∣ 3^e := pow_dvd_pow 3 h
      rw [pow_succ]
      exact (choose_three_three_scaled_mod_243 hdiv).trans (ih (by omega))
    · have hlow : 1 ≤ e := by omega
      interval_cases e
      · decide
      · change Nat.choose 81 27 ≡ 84 [MOD 243]
        rw [Nat.choose_eq_factorial_div_factorial (by decide : 27 ≤ 81)]
        decide

#print axioms choose_three_at_two_powers
#print axioms choose_three_at_composite_three_powers

end JacobsthalScaling

/-!
For positive n, the congruence (3n choose n) = 3 modulo 9 holds
exactly when n is a power of 3. Lucas's theorem applied to
(3(n-1)+2 choose n-1) detects a transition from digit 2 to digit 1
with factor 2, and any increase with factor 0.
-/

namespace DetlefsTernary
open scoped Nat

private def residue (b m : ℕ) : ℕ := (3 * m + b).choose m % 3

private theorem residue_step (b m : ℕ) (hb : b < 3) :
    residue b m = (b.choose (m % 3) * residue (m % 3) (m / 3)) % 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
    (n := 3 * m + b) (k := m)
  change (3 * m + b).choose m % 3 =
    (((3 * m + b) % 3).choose (m % 3) * ((3 * m + b) / 3).choose (m / 3)) % 3 at h
  have hm : 3 * (m / 3) + m % 3 = m := by omega
  unfold residue
  rw [show (3 * m+b)%3=b by omega, show (3*m+b)/3=m by omega] at h
  rw [hm, h]
  exact (Nat.mul_mod _ _ _).trans (by rw [Nat.mod_mul_mod])

private theorem three_dvd_of_pow {a : ℕ} (h : ∃ e : ℕ, a + 1 = 3 ^ e) (ha : a ≠ 0) :
    3 ∣ a + 1 := by
  obtain ⟨e, he⟩ := h
  cases e with
  | zero => simp at he; contradiction
  | succ e => rw [he, pow_succ]; exact dvd_mul_left _ _

private theorem residue_cases (m : ℕ) :
    residue 0 m = (if m = 0 then 1 else 0) ∧
    residue 1 m ≠ 2 ∧
    (residue 2 m = 1 ↔ ∃ e : ℕ, m + 1 = 3 ^ e) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hz : m = 0
    · subst m
      have hw : ∃ e : ℕ, 0 + 1 = 3 ^ e := ⟨0, rfl⟩
      simp [residue, hw]
    let q := m / 3
    let d := m % 3
    have hq : q < m := by dsimp [q]; omega
    have hmd : m = 3 * q + d := by dsimp [q, d]; omega
    have hlt : d < 3 := by dsimp [d]; omega
    obtain ⟨h0, h1, h2⟩ := ih q hq
    have step {b : ℕ} (hb : b < 3) : residue b m = (b.choose d * residue d q) % 3 :=
      residue_step b m hb
    have hres (b : ℕ) : residue b q < 3 := Nat.mod_lt _ (by decide)
    have hfalse (hd : d < 2) : ¬ ∃ e : ℕ, m + 1 = 3 ^ e := by
      intro he
      have hdvd := three_dvd_of_pow he hz
      omega
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with hd0 | hd1 | hd2
    · have hq0 : q ≠ 0 := by omega
      have hs (b : ℕ) (hb : b < 3) : residue b m = 0 := by
        rw [step hb, hd0, Nat.choose_zero_right, h0, if_neg hq0]
      rw [hs 0 (by decide), hs 1 (by decide), hs 2 (by decide), if_neg hz]
      simp [hfalse (by omega)]
    · have hs0 : residue 0 m = 0 := by rw [step (b := 0) (by decide), hd1]; simp
      have hs1 : residue 1 m = residue 1 q := by
        rw [step (b := 1) (by decide), hd1, Nat.choose_self, one_mul, Nat.mod_eq_of_lt (hres 1)]
      have hs2 : residue 2 m ≠ 1 := by
        rw [step (b := 2) (by decide), hd1, show Nat.choose 2 1 = 2 by decide]
        have := hres 1
        omega
      exact ⟨by rw [hs0, if_neg hz], hs1 ▸ h1, iff_of_false hs2 (hfalse (by omega))⟩
    · have hs0 : residue 0 m = 0 := by rw [step (b := 0) (by decide), hd2]; simp
      have hs1 : residue 1 m = 0 := by
        rw [step (b := 1) (by decide), hd2, Nat.choose_eq_zero_of_lt (by decide)]
        simp
      have hs2 : residue 2 m = residue 2 q := by
        rw [step (b := 2) (by decide), hd2, Nat.choose_self, one_mul, Nat.mod_eq_of_lt (hres 2)]
      refine ⟨by rw [hs0, if_neg hz], by rw [hs1]; decide, ?_⟩
      rw [hs2, h2]
      constructor
      · rintro ⟨e, he⟩
        refine ⟨e+1, ?_⟩
        rw [pow_succ, ← he]
        omega
      · rintro ⟨e, he⟩
        cases e with
        | zero => simp at he; contradiction
        | succ e =>
          refine ⟨e, ?_⟩
          rw [pow_succ] at he
          omega

private theorem choose_three_mul_succ (m : ℕ) :
    (3 * (m + 1)).choose (m + 1) = 3 * (3 * m + 2).choose m := by
  have h := Nat.add_one_mul_choose_eq (3 * m + 2) m
  rw [show 3 * m + 2 + 1 = 3 * (m + 1) by omega] at h
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < m + 1)
  rw [← h]
  ring

/-- Among positive indices, the coefficient is 3 modulo 9 exactly at powers of 3. -/
theorem choose_three_mod_nine_iff_power {n : ℕ} (hn : 0 < n) :
    (3 * n).choose n ≡ 3 [MOD 9] ↔ ∃ e : ℕ, n = 3 ^ e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_eq_add_one, choose_three_mul_succ]
  change ((3 * (3 * m + 2).choose m) % 9 = 3) ↔ _
  have H := (residue_cases m).2.2
  unfold residue at H
  exact (show ((3 * (3 * m + 2).choose m) % 9 = 3) ↔
      (3 * m + 2).choose m % 3 = 1 by omega).trans H

/-- A non-power of 3 divisible by 3 cannot pass the test modulo n³. -/
theorem not_congruent_of_three_dvd_not_power {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n)
    (hpow : ¬ ∃ e : ℕ, n = 3 ^ e) : ¬ (3 * n).choose n ≡ 3 [MOD n ^ 3] := by
  intro hh
  have hd : 9 ∣ n ^ 3 := dvd_trans (show 9 ∣ 3 ^ 3 by decide) (pow_dvd_pow_of_dvd h3 3)
  exact hpow ((choose_three_mod_nine_iff_power hn).mp (hh.of_dvd hd))

/-- The factor 3 is impossible in the even branch of A005809. -/
theorem not_congruent_of_six_dvd {n : ℕ} (hn : 0 < n) (h2 : n % 2 = 0)
    (h3 : 3 ∣ n) : ¬ (3 * n).choose n ≡ 3 [MOD n ^ 3] := by
  apply not_congruent_of_three_dvd_not_power hn h3
  rintro ⟨e, rfl⟩
  have hodd : Odd (3 ^ e) := (show Odd (3 : ℕ) by decide).pow
  have := Nat.odd_iff.mp hodd
  omega

#print axioms choose_three_mod_nine_iff_power
#print axioms not_congruent_of_three_dvd_not_power
#print axioms not_congruent_of_six_dvd

end DetlefsTernary

namespace DetlefsTernary
open scoped Nat

/-- The factor 3 is possible only at the prime index 3. -/
theorem eq_three_of_congruent_of_three_dvd {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n)
    (hh : (3*n).choose n ≡ 3 [MOD n ^ 3]) : n = 3 := by
  have hd : 9 ∣ n ^ 3 := dvd_trans (show 9 ∣ 3 ^ 3 by decide) (pow_dvd_pow_of_dvd h3 3)
  obtain ⟨e, rfl⟩ := (choose_three_mod_nine_iff_power hn).mp (hh.of_dvd hd)
  by_contra hne
  have he : 2 ≤ e := by
    by_contra! h
    interval_cases e
    · norm_num at h3
    · norm_num at hne
  have hm : 243 ∣ (3 ^ e) ^ 3 := by
    rw [← pow_mul]
    exact pow_dvd_pow 3 (by omega : 5 ≤ e * 3)
  have hc := (JacobsthalScaling.choose_three_at_composite_three_powers he).symm.trans (hh.of_dvd hm)
  exact (by decide : ¬ (84 ≡ 3 [MOD 243])) hc

/-- A positive power of two greater than one fails the original congruence. -/
theorem not_congruent_at_positive_power_two {e : ℕ} (he : 0 < e) :
    ¬ (3*2^e).choose (2^e) ≡ 3 [MOD (2^e) ^ 3] := by
  intro hh
  have hm : 8 ∣ (2 ^ e) ^ 3 := pow_dvd_pow_of_dvd
    (by simpa using pow_dvd_pow 2 (show 1 ≤ e by omega)) 3
  have hc := (JacobsthalScaling.choose_three_at_two_powers he).symm.trans (hh.of_dvd hm)
  exact (by decide : ¬ (7 ≡ 3 [MOD 8])) hc

/-- The even branch can omit all multiples of 3 and all pure powers of 2. -/
theorem exclude_even_three_or_two_power (n : ℕ) (hn : 102 ≤ n) (h2 : n % 2 = 0)
    (hh : (3∣n) ∨ ∃ e : ℕ, n=2^e) : ¬ (3*n).choose n ≡ 3 [MOD n^3] := by
  rcases hh with h3 | ⟨e, rfl⟩
  · exact not_congruent_of_six_dvd (by omega) h2 h3
  · apply not_congruent_at_positive_power_two
    by_contra! h
    have he : e = 0 := by omega
    subst e
    norm_num at hn

#print axioms eq_three_of_congruent_of_three_dvd
#print axioms not_congruent_at_positive_power_two
#print axioms exclude_even_three_or_two_power
end DetlefsTernary
