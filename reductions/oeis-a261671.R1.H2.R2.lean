import OMAReductions.R_oeis_a261671_R1

/-!
For the A261671 branch d ≡ 9 (mod 32), the remaining obstructions are a new
cycle or an orbit tending to infinity. Any such cycle has a least element,
which must lie in one of the three classes left by the verified descent lemmas
of the parent reduction (credit @loopstudioapp).
-/

open Filter Function OMA.S_oeis_a261671 OMA.R_oeis_a261671_R1

namespace OMA.R_oeis_a261671_R1_H2_R2

/-- Classify the least elements of odd periodic orbits in the three
remaining residue classes. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 32 = 1 ∨ m % 32 = 9 ∨ m % 32 = 17 →
    (∀ j : ℕ, m ≤ f^[j] m) →
    (∃ k : ℕ, 0 < k ∧ f^[k] m = m) →
    m ∈ ({1, 9, 33} : Finset ℕ)

/-- An orbit starting in the residue-nine branch does not tend to infinity. -/
def H2 : Prop :=
  ∀ d : ℕ, d % 32 = 9 → ¬ Tendsto (fun j : ℕ ↦ f^[j] d) atTop atTop

theorem f_odd {d : ℕ} (h : d % 2 = 1) : f d % 2 = 1 := by
  by_cases h4 : d % 4 = 1
  · rw [f_one h4]
    omega
  · have hs : d % 4 = 3 := by omega
    rw [f_three hs]
    omega

theorem iterate_odd {d : ℕ} (h : d % 2 = 1) (j : ℕ) : f^[j] d % 2 = 1 := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact f_odd ih

theorem reaches_periodic {d : ℕ}
    (h : ¬ Tendsto (fun j : ℕ ↦ f^[j] d) atTop atTop) :
    ∃ i k : ℕ, 0 < k ∧ f^[k] (f^[i] d) = f^[i] d := by
  by_contra! hnone
  apply h
  apply Function.Injective.nat_tendsto_atTop
  intro i j hij
  have no_forward {a b : ℕ} (hab : f^[a] d = f^[b] d) : ¬ a < b := by
    intro hlt
    apply hnone a (b - a) (by omega)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, ← hab]
  exact le_antisymm (le_of_not_gt (no_forward hij.symm)) (le_of_not_gt (no_forward hij))

theorem minimal_odd_residue {m : ℕ} (hodd : m % 2 = 1)
    (hmin : ∀ j : ℕ, m ≤ f^[j] m) :
    m % 32 = 1 ∨ m % 32 = 9 ∨ m % 32 = 17 := by
  have no3 : m % 4 ≠ 3 := by
    intro h
    have le := hmin 1
    change m ≤ f m at le
    rw [f_three h] at le
    omega
  have no5 : m % 8 ≠ 5 := by
    intro h
    have le := hmin 3
    rw [it3 h] at le
    omega
  have no25 : m % 32 ≠ 25 := by
    intro h
    have le := hmin 6
    rw [it6 h] at le
    omega
  omega

theorem main : H1 → H2 → OMA.R_oeis_a261671_R1.H2 := by
  classical
  intro hcycle hbounded d hd
  obtain ⟨i, k, hk, hperiod⟩ := reaches_periodic (hbounded d hd)
  let x := f^[i] d
  have hnonempty : ∃ t : ℕ, ∃ j : ℕ, f^[j] x = t := ⟨x, 0, rfl⟩
  let m := Nat.find hnonempty
  have hreach : ∃ j : ℕ, f^[j] x = m := Nat.find_spec hnonempty
  obtain ⟨j, hj⟩ := hreach
  have hmin (l : ℕ) : m ≤ f^[l] m := Nat.find_min' hnonempty
    ⟨l + j, by rw [Function.iterate_add_apply, hj]⟩
  have hp : f^[k] m = m := by
    change f^[k] x = x at hperiod
    rw [← hj, ← Function.iterate_add_apply, Nat.add_comm k j,
      Function.iterate_add_apply, hperiod]
  have hodd : m % 2 = 1 := by
    rw [← hj]
    exact iterate_odd (iterate_odd (show d % 2 = 1 by omega) i) j
  refine ⟨j + i, ?_⟩
  rw [Function.iterate_add_apply]
  change f^[j] x ∈ _
  rw [hj]
  exact hcycle m (minimal_odd_residue hodd hmin) hmin ⟨k, hk, hp⟩

end OMA.R_oeis_a261671_R1_H2_R2
