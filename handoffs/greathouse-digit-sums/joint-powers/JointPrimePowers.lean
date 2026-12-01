import Mathlib
open Finset Matrix
namespace DigitalPowerSums

/-- Transpose of the minor from the first digit-power weights and the selected digits. -/
def powerMinor {K : Type*} [CommRing K] {r : ℕ} (v : Fin r → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of (fun i j => v i ^ (j.val+1))

theorem det_powerMinor {K : Type*} [CommRing K] {r : ℕ} (v : Fin r → K) :
    (powerMinor v).det = (∏ i, v i) * (Matrix.vandermonde v).det := by
  convert Matrix.det_mul_column v (Matrix.vandermonde v) using 1
  unfold powerMinor
  congr 1
  ext i j
  simp [Matrix.vandermonde_apply, pow_succ, mul_comm]

theorem det_powerMinor_ne_zero {K : Type*} [CommRing K] [IsDomain K] {r : ℕ}
    (v : Fin r → K) (hi : Function.Injective v) (hn : ∀ i, v i ≠ 0) :
    (powerMinor v).det ≠ 0 := by
  rw [det_powerMinor]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i))
    (Matrix.det_vandermonde_ne_zero_iff.mpr hi)

theorem powerMinor_units {p r : ℕ} [Fact p.Prime] (hr : r < p) :
    (powerMinor (fun i : Fin r => ((i.val+1 : ℕ) : ZMod p))).det ≠ 0 := by
  apply det_powerMinor_ne_zero
  · intro i j h
    apply Fin.ext
    have hh := congrArg ZMod.val h
    have hi : i.val+1 < p := by omega
    have hj : j.val+1 < p := by omega
    change ((↑(i.val+1) : ZMod p)).val = ((↑(j.val+1) : ZMod p)).val at hh
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hh
    omega
  · intro i h
    have hh := congrArg ZMod.val h
    have hi : i.val+1 < p := by omega
    change ((↑(i.val+1) : ZMod p)).val = (0 : ZMod p).val at hh
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, ZMod.val_zero] at hh
    omega


/-- Fermat's theorem collapses the positive exponents to 1 through p−1,
including the zero-digit case. -/
theorem exponent_periodic {p : ℕ} [Fact p.Prime] (x : ZMod p) (j : ℕ) :
    x^(j+1) = x^(j % (p-1) + 1) := by
  by_cases hx : x=0
  · simp [hx]
  · have hh : x^j = x^(j%(p-1)) := by
      nth_rw 1 [← Nat.mod_add_div j (p-1)]
      rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one]
    rw [pow_succ, hh, ← pow_succ]

theorem powers_survival_card {p r : ℕ} [Fact p.Prime] (hr : r < p)
    (tail : Fin r → ZMod p) :
    Fintype.card {v : Fin r → ZMod p //
      ∀ i : Fin r, (∑ j : Fin r, ((j.val+1 : ℕ) : ZMod p) ^ (i.val+1) * v j) + tail i ≠ 0}
      = (p-1)^r := by
  classical
  let A := (powerMinor fun j : Fin r => ((j.val+1 : ℕ) : ZMod p)).transpose
  have ha : A.det ≠ 0 := by simpa [A] using powerMinor_units hr
  let e := Equiv.ofBijective A.mulVec (Finite.surjective_iff_bijective.mp
    (Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr
      (isUnit_iff_ne_zero.mpr ha))))
  let g : (Fin r → ZMod p) ≃ (Fin r → ZMod p) := e.trans (Equiv.addRight tail)
  let equiv := g.subtypeEquiv (p := fun v => ∀ i : Fin r,
    (∑ j : Fin r, ((j.val+1 : ℕ) : ZMod p) ^ (i.val+1) * v j) + tail i ≠ 0)
    (q := fun w => ∀ i : Fin r, w i ≠ 0) (fun _ => Iff.rfl)
  let e2 := Equiv.subtypePiEquivPi (α := Fin r) (β := fun _ => ZMod p)
    (p := fun _ a => a ≠ 0)
  rw [Fintype.card_congr (equiv.trans e2), Fintype.card_pi]
  have hc : Fintype.card {x : ZMod p // x ≠ 0} = p-1 := by
    rw [Fintype.card_subtype_compl (fun x : ZMod p => x=0)]
    simp
  simp [hc]

/-- Every jointly prime residue condition with positive exponents is attained
on the coefficient vector corresponding to a single digit 1. -/
theorem one_vector_feasible {b : ℕ} (hb : 0 < b) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∑ j : Fin b, ((j.val+1 : ℕ) : ZMod p)^k * (if j.val=0 then (1:ZMod p) else 0) = 1 := by
  have hz (j : Fin b) : j.val=0 ↔ j=⟨0,hb⟩ := by simp [Fin.ext_iff]
  simp [hz, mul_ite]
end DigitalPowerSums
#print axioms DigitalPowerSums.det_powerMinor
#print axioms DigitalPowerSums.det_powerMinor_ne_zero
#print axioms DigitalPowerSums.powerMinor_units
#print axioms DigitalPowerSums.exponent_periodic
#print axioms DigitalPowerSums.powers_survival_card
#print axioms DigitalPowerSums.one_vector_feasible