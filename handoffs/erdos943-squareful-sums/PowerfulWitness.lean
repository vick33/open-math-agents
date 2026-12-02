import PowerfulNormalization
import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution
namespace OMA.SquarefulSum
open Nat AdditiveCombinatorics

theorem powerful_times {u v : ℕ} (hu : Powerful u) (hv : Powerful v) : Powerful (u*v) := by
  apply (powerful_iff _).mpr
  intro p hp h
  rcases hp.dvd_mul.mp h with h | h
  · exact dvd_mul_of_dvd_left ((powerful_iff _).mp hu p hp h) v
  · exact dvd_mul_of_dvd_right ((powerful_iff _).mp hv p hp h) u

theorem square_cube_powerful (a b : ℕ) : Powerful (a^2*b^3) := by
  apply powerful_times (square_powerful _)
  apply (powerful_iff _).mpr
  intro p h hdiv
  have hb := h.dvd_of_dvd_pow hdiv
  exact (pow_dvd_pow_of_dvd hb 2).trans (pow_dvd_pow b (by decide : 2≤3))

structure RepWitness where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def RepWitness.pair (w : RepWitness) : ℕ × ℕ := (w.a^2*w.b^3,w.c^2*w.d^3)

private theorem cert_lower_general (A : Set ℕ) (n : ℕ) (rows : List RepWitness)
    (covers : ∀ w ∈ rows, w.pair.1 ∈ A ∧ w.pair.2 ∈ A)
    (ok : rows.all (fun w => decide (w.pair.1+w.pair.2=n))=true)
    (uniqueFirst : (rows.map (fun w => w.pair.1)).Nodup) : rows.length ≤ sumRep A n := by
  classical
  have nd : (rows.map RepWitness.pair).Nodup := by
    apply List.Nodup.of_map Prod.fst
    simpa [List.map_map,Function.comp_def] using uniqueFirst
  rw [sumRep_def A n]
  calc
    rows.length = (rows.map RepWitness.pair).toFinset.card := by simp [List.toFinset_card_of_nodup nd]
    _ ≤ _ := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
      rw [Finset.mem_filter]
      refine ⟨?_,covers w hw⟩
      have hn : w.pair.1+w.pair.2=n := of_decide_eq_true ((List.all_eq_true.mp ok) w hw)
      simpa using hn

theorem cert_lower (n : ℕ) (rows : List RepWitness)
    (ok : rows.all (fun w => decide (w.pair.1+w.pair.2=n))=true)
    (uniqueFirst : (rows.map (fun w => w.pair.1)).Nodup) : rows.length ≤ sumRep {t : ℕ | Powerful t} n :=
  cert_lower_general _ n rows (fun w _ => ⟨square_cube_powerful w.a w.b,square_cube_powerful w.c w.d⟩) ok uniqueFirst

#print axioms cert_lower
end OMA.SquarefulSum
