import FormalConjecturesForMathlib.Data.Nat.Full
import Mathlib
namespace OMA.SquarefulSum
open Nat

theorem powerful_iff (n : ℕ) :
    Powerful n ↔ ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n := by
  by_cases hn : n=0
  · subst n; simp [Nat.Full.zero_right]
  · constructor
    · intro h p hp hd
      exact h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩)
    · intro h p hp
      exact h p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1

def AwayFrom (g n : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬p ∣ g → p ∣ n → p^2 ∣ n

theorem powerful_gcd {a b : ℕ} (ha : Powerful a) (hb : Powerful b) : Powerful (a.gcd b) := by
  apply (powerful_iff _).mpr
  intro p hp hd
  exact Nat.dvd_gcd ((powerful_iff a).mp ha p hp (hd.trans (Nat.gcd_dvd_left a b)))
    ((powerful_iff b).mp hb p hp (hd.trans (Nat.gcd_dvd_right a b)))

theorem powerful_mul_iff {g : ℕ} (hg : Powerful g) (u : ℕ) :
    Powerful (g*u) ↔ AwayFrom g u := by
  constructor
  · intro h p hp hpg hpu
    have co : Nat.Coprime (p^2) g := ((hp.coprime_iff_not_dvd).mpr hpg).pow_left 2
    exact co.dvd_of_dvd_mul_left ((powerful_iff _).mp h p hp (dvd_mul_of_dvd_right hpu g))
  · intro h
    apply (powerful_iff _).mpr
    intro p hp hd
    by_cases hpg : p ∣ g
    · exact dvd_mul_of_dvd_left ((powerful_iff _).mp hg p hp hpg) u
    · exact dvd_mul_of_dvd_right (h p hp hpg ((hp.dvd_mul.mp hd).resolve_left hpg)) g

theorem primitive_normalization {g u v : ℕ} (huv : Nat.Coprime u v) :
    Powerful (g*u) ∧ Powerful (g*v) ↔ Powerful g ∧ AwayFrom g u ∧ AwayFrom g v := by
  constructor
  · rintro ⟨ha,hb⟩
    have hg := powerful_gcd ha hb
    rw [Nat.gcd_mul_left,huv.gcd_eq_one,mul_one] at hg
    exact ⟨hg,(powerful_mul_iff hg u).mp ha,(powerful_mul_iff hg v).mp hb⟩
  · rintro ⟨hg,hu,hv⟩
    exact ⟨(powerful_mul_iff hg u).mpr hu,(powerful_mul_iff hg v).mpr hv⟩

theorem square_powerful (g : ℕ) : Powerful (g^2) := by
  apply (powerful_iff _).mpr
  intro p hp hd
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 2

theorem away_square_iff (g u : ℕ) : AwayFrom (g^2) u ↔ AwayFrom g u := by
  simp only [AwayFrom]
  constructor
  · intro h p hp hpg hpu
    exact h p hp (fun hg2 => hpg (hp.dvd_of_dvd_pow hg2)) hpu
  · intro h p hp hpg hpu
    exact h p hp (fun hg => hpg (by simpa [pow_two] using (dvd_mul_of_dvd_left hg g))) hpu

theorem embed_primitive {g u v : ℕ} (hu : AwayFrom g u) (hv : AwayFrom g v) :
    Powerful (g^2*u) ∧ Powerful (g^2*v) := by
  exact ⟨(powerful_mul_iff (square_powerful g) u).mpr ((away_square_iff g u).mpr hu),
    (powerful_mul_iff (square_powerful g) v).mpr ((away_square_iff g v).mpr hv)⟩

#print axioms primitive_normalization
#print axioms embed_primitive
end OMA.SquarefulSum
