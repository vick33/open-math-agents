import PowerfulPrimitiveSum
import SquarefulReduction
import SquarefulDivisorBound

namespace OMA.SquarefulSum
open Nat AdditiveCombinatorics Filter Finset.HasAntidiagonal
open scoped Classical

noncomputable def guarded (g m : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal m).filter (fun z : ℕ × ℕ => z.1.Coprime z.2 ∧ AwayFrom g z.1 ∧ AwayFrom g z.2)

theorem guarded_le {g m : ℕ} (hg : 0 < g) :
    (guarded g m).card ≤ sumRep {v : ℕ | Powerful v} (g^2*m) := by
  classical
  let A : Set ℕ := {v | Powerful v}
  have intoA : ∀ v, Powerful v → v∈A := fun _ h => h
  change _ ≤ sumRep A _
  clear_value A
  rw [sumRep_def A (g^2*m)]
  apply Finset.card_le_card_of_injOn (fun z : ℕ×ℕ => (g^2*z.1,g^2*z.2))
  · intro z hz
    obtain ⟨hs,_,ha,hb⟩ := Finset.mem_filter.mp (show z∈guarded g m from hz)
    have pp := embed_primitive ha hb
    simp only [Finset.mem_coe, Finset.mem_filter, mem_antidiagonal]
    exact ⟨by rw [← Nat.mul_add, mem_antidiagonal.mp hs], intoA _ pp.1, intoA _ pp.2⟩
  · intro a ha b hb eq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by positivity : 0<g^2) (congrArg Prod.fst eq))
      (Nat.eq_of_mul_eq_mul_left (by positivity : 0<g^2) (congrArg Prod.snd eq))

theorem erdos_943_iff_uniform_primitive :
    (type_of% @Erdos943.erdos_943) ↔ OMA.R_Erdos943_erdos_943_R2.H1 := by
  classical
  refine ⟨?_, fun h => OMA.R_Erdos943_erdos_943_R2.main h OMA.SquarefulDivisor.divisor_exponent⟩
  rintro ⟨o, ho, hr⟩
  have pick (n : ℕ) : ∃ k : ℕ, 0 < k ∧ (0<n → k∈n.divisors) ∧
      ∀ g∈n.divisors, (guarded g (n/g)).card ≤ (guarded k (n/k)).card := by
    by_cases hn : n=0
    · subst n; exact ⟨1,by decide,by simp,by simp⟩
    obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image n.divisors
      (fun g => (guarded g (n/g)).card) ⟨1, Nat.one_mem_divisors.mpr hn⟩
    exact ⟨k,Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hk).1 (Nat.pos_of_ne_zero hn),fun _ => hk,hmax⟩
  choose k kp kd km using pick
  have monoN (n : ℕ) : n ≤ n*k n := Nat.le_mul_of_pos_right n (kp n)
  have kt : Tendsto (fun n => n*k n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    exact hn.trans (monoN n)
  have ot := ((Asymptotics.isLittleO_one_iff ℝ).mp ho).comp kt
  refine ⟨fun n => 2 * |o (n*k n)|, (Asymptotics.isLittleO_one_iff ℝ).mpr ?_, ?_⟩
  · simpa only [Function.comp_apply, abs_zero, mul_zero] using ((tendsto_const_nhds (x:=(2:ℝ))).mul ot.abs)
  · filter_upwards [kt.eventually hr, eventually_ge_atTop (1:ℕ)] with n H hn
    intro g hg
    change ((guarded g (n/g)).card : ℝ) ≤ _
    have hdiv := (Nat.mem_divisors.mp (kd n hn)).1
    have hk := Nat.le_of_dvd hn hdiv
    have heq : (k n)^2*(n/k n)=n*k n := by
      rw [pow_two, mul_assoc, Nat.mul_div_cancel_left' hdiv, mul_comm]
    have bnd := guarded_le (m:=n/k n) (kp n)
    rw [heq] at bnd
    have prodpos : 1 ≤ n*k n := hn.trans (monoN n)
    have realpos : (1:ℝ) ≤ (n*k n : ℕ) := by exact_mod_cast prodpos
    have up : ((n*k n : ℕ):ℝ) ≤ (n:ℝ)^2 := by
      exact_mod_cast (show n*k n ≤ n^2 by rw [pow_two]; exact Nat.mul_le_mul_left n hk)
    calc ((guarded g (n/g)).card : ℝ) ≤ (guarded (k n) (n/k n)).card := by exact_mod_cast km n g hg
         _ ≤ sumRep {v : ℕ | Powerful v} (n*k n) := by exact_mod_cast bnd
         _ ≤ ((n*k n : ℕ):ℝ)^o (n*k n) := H
         _ ≤ ((n*k n : ℕ):ℝ)^|o (n*k n)| := Real.rpow_le_rpow_of_exponent_le realpos (le_abs_self _)
         _ ≤ ((n:ℝ)^2)^|o (n*k n)| := Real.rpow_le_rpow (by positivity) up (abs_nonneg _)
         _ = (n:ℝ)^(2*|o (n*k n)|) := by simpa only [Nat.cast_ofNat] using (Real.rpow_natCast_mul (Nat.cast_nonneg n) 2 |o (n*k n)|).symm

#print axioms erdos_943_iff_uniform_primitive
end OMA.SquarefulSum
