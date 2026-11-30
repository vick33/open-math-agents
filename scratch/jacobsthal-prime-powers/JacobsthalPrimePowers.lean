import Mathlib

/-!
Jacobsthal's cubic step for simultaneous scaling by a prime power.
We compare blocks of p-units in a factorial, using paired factors
at i and q-i for q a positive power of p. See Meštrović, Variations of
Lucas’ Theorem Modulo Prime Powers, arXiv:1301.0252, for the classical congruence.
-/

namespace JacobsthalPrimePowers

open Finset
open scoped Nat

private def unitResidues (p q : ℕ) : Finset ℕ := (Ico 1 q).filter fun i => ¬ p ∣ i

private theorem mem_unitResidues {p q i : ℕ} :
    i ∈ unitResidues p q ↔ 1 ≤ i ∧ i < q ∧ ¬ p ∣ i := by
  simp [unitResidues, and_assoc]

private theorem isUnit_cast_of_prime_not_dvd {p k n : ℕ} (hp : p.Prime)
    (hk : ¬ p ∣ k) : IsUnit (k : ZMod (p ^ n)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hk).symm.pow_right n)

private theorem sum_inverse_sq_units {q : ℕ} [NeZero q]
    (h2 : Nat.Coprime 2 q) (h3 : Nat.Coprime 3 q) :
    ∑ u : (ZMod q)ˣ, (((u⁻¹ : (ZMod q)ˣ) : ZMod q)) ^ 2 = 0 := by
  let w : (ZMod q)ˣ := ZMod.unitOfCoprime 2 h2
  let S : ZMod q := ∑ u : (ZMod q)ˣ, (((u⁻¹ : (ZMod q)ˣ) : ZMod q)) ^ 2
  let e := Equiv.mulLeft w⁻¹
  have H := (Fintype.sum_equiv e
    (fun u => (((((e u)⁻¹ : (ZMod q)ˣ) : ZMod q))) ^ 2)
    (fun u => (((u⁻¹ : (ZMod q)ˣ) : ZMod q)) ^ 2)
    (fun u => rfl)).symm
  have hscale : S = 4 * S := by
    calc
      S = ∑ u : (ZMod q)ˣ, (((((e u)⁻¹ : (ZMod q)ˣ) : ZMod q))) ^ 2 := H
      _ = 4 * S := by
        rw [show 4*S = ∑ u : (ZMod q)ˣ, (4 : ZMod q) *
          (((u⁻¹ : (ZMod q)ˣ) : ZMod q)) ^ 2 from by simp [S, Finset.mul_sum]]
        refine sum_congr rfl fun u _ => ?_
        change (((((w⁻¹*u)⁻¹ : (ZMod q)ˣ) : ZMod q))) ^ 2 = _
        rw [mul_inv_rev, inv_inv, Units.val_mul, show (w : ZMod q) = 2 from ZMod.coe_unitOfCoprime 2 h2]
        ring
  have hz : (3 : ZMod q) * S = 0 := by linear_combination -hscale
  have hu : IsUnit (3 : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr h3
  exact hu.mul_left_cancel (hz.trans (mul_zero _).symm)

private theorem sum_inverse_sq_residues {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hk : 0 < k) :
    ∑ i ∈ unitResidues p (p ^ k), ((i : ZMod (p ^ k))⁻¹) ^ 2 = 0 := by
  let q := p ^ k
  have hq1 : 1 < q := Nat.one_lt_pow (by omega) hp.one_lt
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨hq1⟩
  have hcp {a : ℕ} (ha : ¬ p ∣ a) : Nat.Coprime a q :=
    (hp.coprime_iff_not_dvd.mpr ha).symm.pow_right k
  let e (i : ℕ) (hi : i ∈ unitResidues p q) : (ZMod q)ˣ :=
    ZMod.unitOfCoprime i (hcp (mem_unitResidues.mp hi).2.2)
  change ∑ i ∈ unitResidues p q, ((i : ZMod q)⁻¹) ^ 2 = 0
  calc
    _ = ∑ u : (ZMod q)ˣ, (((u⁻¹ : (ZMod q)ˣ) : ZMod q)) ^ 2 := by
      refine sum_bij (fun i hi => e i hi) (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro a ha b hb he
        have hv := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q).val) he
        change ((e a ha : ZMod q).val = (e b hb : ZMod q).val) at hv
        simpa [e, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_unitResidues.mp ha).2.1,
          Nat.mod_eq_of_lt (mem_unitResidues.mp hb).2.1] using hv
      · intro u _
        let i := (u : ZMod q).val
        have hi0 : 1 ≤ i := by
          by_contra! h
          have hzero : i = 0 := by omega
          have he := ZMod.natCast_zmod_val (u : ZMod q)
          change (i : ZMod q) = (u : ZMod q) at he
          rw [hzero, Nat.cast_zero] at he
          exact (Units.ne_zero u) he.symm
        have hiq : i < q := ZMod.val_lt _
        have hcop := ZMod.val_coe_unit_coprime u
        have hndvd : ¬ p ∣ i := by
          intro h
          have hpq : p ∣ q := dvd_pow_self p (by omega)
          have h1 := Nat.dvd_gcd h hpq
          rw [hcop.gcd_eq_one] at h1
          exact hp.ne_one (Nat.dvd_one.mp h1)
        have hi : i ∈ unitResidues p q := mem_unitResidues.mpr ⟨hi0, hiq, hndvd⟩
        refine ⟨i, hi, Units.ext ?_⟩
        exact (ZMod.coe_unitOfCoprime _ _).trans (ZMod.natCast_zmod_val (u : ZMod q))
      · intro i hi
        rw [← ZMod.inv_coe_unit, show (e i hi : ZMod q) = i from ZMod.coe_unitOfCoprime _ _]
    _ = 0 := sum_inverse_sq_units
      (hcp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
      (hcp (Nat.not_dvd_of_pos_of_lt (by omega) hp3))

#print axioms sum_inverse_sq_residues

private theorem prod_one_add_square_zero {R : Type*} [CommRing R] {ι : Type*}
    (S : Finset ι) (u : ι → R) {v : R} (hv : v ^ 2 = 0) :
    ∏ i ∈ S, (1 + v * u i) = 1 + v * ∑ i ∈ S, u i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi, ih]
    linear_combination u i * (∑ j ∈ S, u j) * hv


private theorem residue_flip {p q i : ℕ} (h : p ∣ q)
    (hi : i ∈ unitResidues p q) : q-i ∈ unitResidues p q := by
  obtain ⟨h0,hq,hp⟩ := mem_unitResidues.mp hi
  refine mem_unitResidues.mpr ⟨by omega, by omega, ?_⟩
  intro hd
  apply hp
  have he := Nat.dvd_sub h hd
  rwa [show q-(q-i)=i by omega] at he

private theorem product_flip {R : Type*} [CommMonoid R] {p q : ℕ}
    (h : p ∣ q) (f : ℕ → R) :
    ∏ i ∈ unitResidues p q, f (q-i) = ∏ i ∈ unitResidues p q, f i := by
  refine prod_bij (fun i _ => q-i) (fun _ hi => residue_flip h hi) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb he
    have := (mem_unitResidues.mp ha).2.1
    have := (mem_unitResidues.mp hb).2.1
    omega
  · intro b hb
    refine ⟨q-b, residue_flip h hb, ?_⟩
    have := (mem_unitResidues.mp hb).2.1
    omega

private def largeBlock (p q j : ℕ) : ℕ :=
  ∏ i ∈ unitResidues p q, (j*q+i)

private theorem paired_blocks {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hk : 0 < k) (j : ℕ) :
    (largeBlock p (p ^ k) j : ZMod ((p ^ k) ^ 3)) =
      (largeBlock p (p ^ k) 0 : ZMod ((p ^ k) ^ 3)) := by
  let q := p ^ k
  have : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  let R := ZMod (q ^ 3)
  let t : R := q
  let S := unitResidues p q
  let B (r : ℕ) : R := ∏ i ∈ S, ((r*q+i : ℕ) : R)
  let a (i : ℕ) : R := (i : R) * ((q-i : ℕ) : R)
  let u (i : ℕ) : R := Ring.inverse (a i)
  let v : R := (j : R) * ((j : R)+1) * t ^ 2
  have hpq : p ∣ q := dvd_pow_self p (by omega)
  have hcp {i : ℕ} (h : ¬ p ∣ i) : i.Coprime q :=
    (hp.coprime_iff_not_dvd.mpr h).symm.pow_right k
  have hn {i : ℕ} (h : i ∈ S) : ¬ p ∣ i := (mem_unitResidues.mp h).2.2
  have hflip {i : ℕ} (h : i ∈ S) : (i : R) + ((q-i : ℕ) : R) = t := by
    rw [← Nat.cast_add, show i+(q-i)=q by have := (mem_unitResidues.mp h).2.1; omega]
  have hnil : t ^ 3 = 0 := by
    change ((q : ℕ) : ZMod (q ^ 3)) ^ 3 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hv : v ^ 2 = 0 := by
    dsimp [v]
    linear_combination ((j : R) ^ 2 * ((j : R) + 1) ^ 2 * t) * hnil
  have hau (i : ℕ) (h : i ∈ S) : IsUnit (a i) :=
    ((ZMod.isUnit_iff_coprime _ _).mpr ((hcp (hn h)).pow_right 3)).mul
      ((ZMod.isUnit_iff_coprime _ _).mpr ((hcp (hn (residue_flip hpq h))).pow_right 3))
  have hu (i : ℕ) (h : i ∈ S) : a i * u i = 1 :=
    Ring.mul_inverse_cancel _ (hau i h)
  let π := ZMod.castHom (dvd_pow_self q (by omega : 3 ≠ 0)) (ZMod q)
  have ht0 : π t = 0 := by simp [t,π]
  have hsum : π (∑ i ∈ S, u i) = 0 := by
    rw [map_sum]
    have hmap (i : ℕ) (h : i ∈ S) :
        π (u i) = -((i : ZMod q)⁻¹) ^ 2 := by
      have ha := congrArg π (hu i h)
      have hiU : IsUnit (i : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr (hcp (hn h))
      have he := congrArg π (hflip h)
      rw [map_add, map_natCast, map_natCast, ht0] at he
      have hneg : ((q-i : ℕ) : ZMod q) = -(i : ZMod q) := eq_neg_of_add_eq_zero_right he
      rw [map_mul, map_one, show a i = (i : R) * ((q-i : ℕ) : R) from rfl,
        map_mul, map_natCast, map_natCast, hneg] at ha
      apply (hiU.mul hiU.neg).mul_left_cancel
      rw [ha]
      calc
        1 = ((i : ZMod q) * (i : ZMod q)⁻¹) ^ 2 := by rw [ZMod.mul_inv_of_unit _ hiU, one_pow]
        _ = _ := by ring
    rw [sum_congr rfl hmap, sum_neg_distrib, show
      (∑ i ∈ S, ((i : ZMod q)⁻¹) ^ 2) = 0 from sum_inverse_sq_residues hp hp3 hk, neg_zero]
  have hdiv : ∃ c : R, (∑ i ∈ S, u i) = t * c := by
    let x := ∑ i ∈ S, u i
    change π x = 0 at hsum
    have hz := congrArg π (ZMod.natCast_zmod_val x)
    rw [map_natCast, hsum] at hz
    obtain ⟨l, hl⟩ := (ZMod.natCast_eq_zero_iff x.val q).mp hz
    refine ⟨l, ?_⟩
    change x = (q : R) * (l : R)
    rw [← Nat.cast_mul, ← hl, ZMod.natCast_zmod_val]
  have hvanish : v * ∑ i ∈ S, u i = 0 := by
    obtain ⟨c, hc⟩ := hdiv
    rw [hc]
    dsimp [v]
    linear_combination ((j : R) * ((j : R) + 1) * c) * hnil
  have hsquare (r : ℕ) :
      B r ^ 2 = ∏ i ∈ S, (((r*q+i : ℕ) : R) * ((r*q+(q-i) : ℕ) : R)) := by
    rw [pow_two]
    calc
      B r * B r = B r * (∏ i ∈ S, ((r*q+(q-i) : ℕ) : R)) :=
        congrArg (B r * ·) (product_flip hpq (fun i => ((r*q+i : ℕ) : R))).symm
      _ = _ := by rw [show B r = ∏ i ∈ S, ((r*q+i : ℕ) : R) from rfl, ← prod_mul_distrib]
  have hkey : B j ^ 2 = B 0 ^ 2 := by
    rw [hsquare, hsquare]
    have he (i : ℕ) (h : i ∈ S) :
        ((j*q+i : ℕ) : R) * ((j*q+(q-i) : ℕ) : R) = a i * (1 + v*u i) := by
      simp only [Nat.cast_add]
      rw [show (((j*q : ℕ) : R)) = (j : R) * t from Nat.cast_mul j q]
      rw [show a i * (1 + v * u i) = a i + v * (a i * u i) by ring, hu i h, mul_one]
      dsimp [a, v]
      linear_combination ((j : R) * t) * hflip h
    rw [prod_congr rfl he, prod_mul_distrib, prod_one_add_square_zero _ _ hv,
      hvanish, add_zero, mul_one]
    simp [a]
  have hU : IsUnit (B j + B 0) := by
    have hmod (r : ℕ) : π (B r) = ∏ i ∈ S, (i : ZMod q) := by
      simp only [B, map_prod]
      exact prod_congr rfl fun i _ => by
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
    have hprod (T : Finset ℕ) (hT : ∀ i ∈ T, ¬p ∣ i) :
        IsUnit (∏ i ∈ T, (i : ZMod q)) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert i T hi ih =>
        rw [prod_insert hi]
        exact ((ZMod.isUnit_iff_coprime _ _).mpr (hcp (hT i (mem_insert_self _ _)))).mul
          (ih fun i hi => hT i (mem_insert_of_mem hi))
    have hc2 : Nat.Coprime 2 q := hcp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    have h2 : IsUnit (((2 : ℕ) : ZMod q)) := (ZMod.isUnit_iff_coprime _ _).mpr hc2
    have hh : IsUnit (π (B j + B 0)) := by
      rw [map_add, hmod, hmod, ← two_mul]
      exact h2.mul (hprod S fun _ => hn)
    let x := B j + B 0
    have he : ((x.val : ℕ) : ZMod q) = π x := by
      simpa only [map_natCast] using congrArg π (ZMod.natCast_zmod_val x)
    change IsUnit (π x) at hh
    rw [← he] at hh
    have hcop := (ZMod.isUnit_iff_coprime x.val q).mp hh
    have hux : IsUnit (x.val : R) := (ZMod.isUnit_iff_coprime _ _).mpr (hcop.pow_right 3)
    change IsUnit x
    rw [show ((x.val : ℕ) : R) = x from ZMod.natCast_zmod_val x] at hux
    exact hux
  have hz : (B j - B 0) * (B j + B 0) = 0 := by linear_combination hkey
  have he : B j = B 0 := sub_eq_zero.mp (hU.mul_right_cancel (hz.trans (zero_mul _).symm))
  simpa only [B, largeBlock, Nat.cast_prod] using he

#print axioms paired_blocks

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


/-- The arithmetic regrouping was proved independently by the coordinating worker. -/
private theorem regroup_nonmultiples {p : ℕ} (hp : 0 < p) (s j : ℕ) :
    (∏ i ∈ (Ico 1 (s*p)).filter (fun i => ¬ p ∣ i), (j*(s*p)+i)) =
      ∏ r ∈ range s, ∏ i ∈ Ico 1 p, ((j*s+r)*p+i) := by
  rw [← Finset.prod_product']
  apply Finset.prod_bij' (fun i _ => (i/p,i%p)) (fun b _ => p*b.1+b.2)
  · intro i hi
    obtain ⟨mem,nd⟩ := Finset.mem_filter.mp hi
    have lim := (Finset.mem_Ico.mp mem).2
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr lim),
      Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun e => nd (Nat.dvd_iff_mod_eq_zero.mpr e)),Nat.mod_lt i hp⟩⟩
  · rintro ⟨r,i⟩ hb
    obtain ⟨rr,ii⟩ := Finset.mem_product.mp hb
    have hrs := Finset.mem_range.mp rr
    obtain ⟨hi,hip⟩ := Finset.mem_Ico.mp ii
    dsimp at *
    have ul : p*r+i < p*(r+1) := by rw [Nat.mul_succ]; omega
    have ub : p*(r+1)≤p*s := Nat.mul_le_mul_left p hrs
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega,ul.trans_le (by simpa [Nat.mul_comm] using ub)⟩,?_⟩
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hip]
    omega
  · intro i _; exact Nat.div_add_mod i p
  · rintro ⟨r,i⟩ hb
    obtain ⟨_,ii⟩ := Finset.mem_product.mp hb
    have h : i<p := (Finset.mem_Ico.mp ii).2
    simp [Nat.mul_add_div hp, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  · intro i _
    dsimp
    calc
      j*(s*p)+i = j*(s*p)+(p*(i/p)+i%p) := by rw [Nat.div_add_mod]
      _ = (j*s+i/p)*p+i%p := by ring

private theorem largeBlock_regroup {p : ℕ} (hp : 0 < p) (s j : ℕ) :
    largeBlock p (s*p) j = ∏ r ∈ range s, blockProduct p (j*s+r) := by
  simpa only [largeBlock, unitResidues, blockProduct] using regroup_nonmultiples hp s j

private def longUnitPart (p q n : ℕ) : ℕ := ∏ j ∈ range n, largeBlock p q j

private theorem unitPart_regroup {p s : ℕ}
    (hgrid : ∀ j, largeBlock p (s*p) j =
      ∏ r ∈ range s, blockProduct p (j*s+r)) (n : ℕ) :
    unitPart p (n*s) = longUnitPart p (s*p) n := by
  induction n with
  | zero => simp [unitPart, longUnitPart]
  | succ n ih =>
    calc
      unitPart p (n.succ*s) =
          unitPart p (n*s) * (∏ r ∈ range s, blockProduct p (n*s+r)) := by
        rw [Nat.succ_mul]
        exact prod_range_add (blockProduct p) (n*s) s
      _ = longUnitPart p (s*p) n * largeBlock p (s*p) n := by rw [ih, hgrid]
      _ = longUnitPart p (s*p) n.succ := (prod_range_succ _ _).symm

private theorem cast_longUnitPart {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hk : 0 < k)
    (n : ℕ) :
    (longUnitPart p (p^k) n : ZMod ((p^k)^3)) =
      (largeBlock p (p^k) 0 : ZMod ((p^k)^3)) ^ n := by
  unfold longUnitPart
  rw [Nat.cast_prod]
  calc
    _ = ∏ _j ∈ range n, (largeBlock p (p^k) 0 : ZMod ((p^k)^3)) :=
      prod_congr rfl fun j _ => paired_blocks hp hp3 hk j
    _ = _ := by simp

private theorem largeBlock_zero_unit {p k : ℕ} (hp : p.Prime) :
    IsUnit (largeBlock p (p ^ k) 0 : ZMod ((p^k)^3)) := by
  unfold largeBlock
  simp only [Nat.cast_prod, zero_mul, zero_add]
  have hu (T : Finset ℕ) (hT : ∀ i ∈ T, ¬p ∣ i) :
      IsUnit (∏ i ∈ T, (i : ZMod ((p^k)^3))) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [prod_insert hi]
      have h := (hp.coprime_iff_not_dvd.mpr (hT i (mem_insert_self _ _))).symm
      exact ((ZMod.isUnit_iff_coprime _ _).mpr ((h.pow_right k).pow_right 3)).mul
        (ih fun i hi' => hT i (mem_insert_of_mem hi'))
  exact hu _ fun i hi => (mem_unitResidues.mp hi).2.2

/-- The cubic Jacobsthal step at any positive depth in the prime-power tower. -/
theorem choose_scaled_prime_power_cube {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (k a b : ℕ) :
    (a*p^(k+1)).choose (b*p^(k+1)) ≡
      (a*p^k).choose (b*p^k) [MOD p^(3*(k+1))] := by
  let s := p^k
  let q := p^(k+1)
  have hs : 0 < s := pow_pos hp.pos _
  have hq : 0 < q := pow_pos hp.pos _
  rw [Nat.mul_comm 3 (k+1), pow_mul]
  change (a*q).choose (b*q) ≡ (a*s).choose (b*s) [MOD q ^ 3]
  by_cases hab : b ≤ a
  swap
  · rw [Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hab) hq),
      Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hab) hs)]
  let c := a-b
  have ha : b+c=a := by omega
  have hh := factorial_choose_cancel (p := p) (a := a*s) (b := b*s) hp.pos
    (Nat.mul_le_mul_right _ hab)
  rw [← Nat.sub_mul] at hh
  have hregroup (n : ℕ) : unitPart p (n*s) = longUnitPart p q n :=
    unitPart_regroup (largeBlock_regroup hp.pos s) n
  have hsq : s*p=q := rfl
  rw [hregroup a, hregroup b, hregroup c, Nat.mul_assoc a, Nat.mul_assoc b, hsq] at hh
  have he : (((a*q).choose (b*q) : ℕ) : ZMod (q^3)) *
      ((longUnitPart p q b : ZMod (q^3)) * (longUnitPart p q c : ZMod (q^3))) =
      ((a*s).choose (b*s) : ZMod (q^3)) * (longUnitPart p q a : ZMod (q^3)) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, hh]
  have hparts (n : ℕ) : (longUnitPart p q n : ZMod (q^3)) =
      (largeBlock p q 0 : ZMod (q^3)) ^ n :=
    cast_longUnitPart hp hp3 (Nat.succ_pos k) n
  rw [hparts b, hparts c, hparts a, ← pow_add, ha] at he
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (((largeBlock_zero_unit (k := k+1) hp).pow a).mul_right_cancel he)

/-- Subsequent steps leave the sixth-power residue of the first scaled term fixed. -/
theorem choose_scaled_stable_mod_six {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {e : ℕ} (he : 0 < e) (a b : ℕ) :
    (a*p^e).choose (b*p^e) ≡ (a*p).choose (b*p) [MOD p^6] := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases hz : e = 0
    · subst e
      simp [Nat.ModEq]
    · have hstep := choose_scaled_prime_power_cube hp hp3 e a b
      exact (hstep.of_dvd (pow_dvd_pow p (by omega))).trans (ih (Nat.pos_of_ne_zero hz))

/-- A composite pure prime power can pass the Detlefs test only if p passes modulo p⁶. -/
theorem binomial_three_prime_power_test {p e : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (he : 2 ≤ e) (h : (3*p^e).choose (p^e) ≡ 3 [MOD (p^e)^3]) :
    (3*p).choose p ≡ 3 [MOD p^6] := by
  have H := choose_scaled_stable_mod_six hp hp3 (by omega : 0 < e) 3 1
  simp only [one_mul] at H
  have hd : p^6 ∣ (p^e)^3 := by
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  exact H.symm.trans (h.of_dvd hd)

/-- The factorial ratio (6n)!/((3n)!(2n)!n!). -/
def factorialRatio (n : ℕ) : ℕ :=
  (6*n).factorial / ((3*n).factorial * (2*n).factorial * n.factorial)

theorem factorialRatio_eq_choose (n : ℕ) :
    factorialRatio n = (6*n).choose (3*n) * (3*n).choose n := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := 6*n) (k := 3*n) (by omega)
  rw [show 6*n-3*n=3*n by omega] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (n := 3*n) (k := n) (by omega)
  rw [show 3*n-n=2*n by omega] at h2
  have he :
      ((6*n).choose (3*n) * (3*n).choose n) * ((3*n).factorial * (2*n).factorial * n.factorial) =
        (6*n).factorial := by
    calc
      _ = ((6*n).choose (3*n) * (3*n).factorial) *
          ((3*n).choose n * n.factorial * (2*n).factorial) := by ring
      _ = _ := by rw [h2, h1]
  rw [factorialRatio, ← he, Nat.mul_div_cancel _ (by positivity)]

/-- The factorial-ratio specialization for the base sequence A113424. -/
theorem factorial_ratio_cubic_scaling {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (n e : ℕ) :
    factorialRatio (n*p^(e+1)) ≡ factorialRatio (n*p^e) [MOD p^(3*(e+1))] := by
  rw [factorialRatio_eq_choose, factorialRatio_eq_choose]
  simp only [← Nat.mul_assoc]
  exact (choose_scaled_prime_power_cube hp hp3 e (6*n) (3*n)).mul
    (choose_scaled_prime_power_cube hp hp3 e (3*n) n)

#print axioms choose_scaled_prime_power_cube
#print axioms choose_scaled_stable_mod_six
#print axioms binomial_three_prime_power_test
#print axioms factorial_ratio_cubic_scaling

end JacobsthalPrimePowers
