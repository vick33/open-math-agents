import Mathlib

/-! Exact arithmetic and elementary deterministic lemmas used in the coset sequencing proof. -/
namespace CosetSequencing

theorem bad_length {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (π : G →+ H) (g : H) (a : List G) (hg : ∀ x ∈ a, π x = g) (hz : a.sum = 0) :
    addOrderOf g ∣ a.length := by
  have hmap (z : List G) (h : ∀ x ∈ z, π x = g) : z.map π = List.replicate z.length g := by
    induction z with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.length_cons, List.replicate_succ, h x (by simp)]
      congr 1
      exact ih (by grind)
  have he : a.map π = List.replicate a.length g := hmap a hg
  have heq : a.length • g = 0 := by
    calc
      _ = (a.map π).sum := by rw [he]; simp
      _ = π a.sum := (map_list_sum π a).symm
      _ = 0 := by simp [hz]
  exact (addOrderOf_dvd_iff_nsmul_eq_zero).mpr heq

theorem small_matching_margin (q : ℚ) (hq : 5 ≤ q) :
    (q+1)/(q+3) + 2*(2*q+2)/((2*q+1)*(2*q-1)) < 1 := by
  have h₁ : 0 < q+3 := by linarith
  have h₂ : 0 < 2*q+1 := by linarith
  have h₃ : 0 < 2*q-1 := by linarith
  have h₄ : 2*(2*q+2)/((2*q+1)*(2*q-1)) < 2/(q+3) := by
    apply (div_lt_div_iff₀ (mul_pos h₂ h₃) h₁).mpr
    nlinarith [mul_nonneg (show 0 ≤ q-5 by linarith) (show 0 ≤ q+1 by linarith)]

  have h₅ : (q+1)/(q+3) + 2/(q+3) = 1 := by rw [← add_div]; field_simp; ring
  linarith

theorem five_steps : (9:ℚ)^5 / (120*8*7*6*5*4) < 1/12 := by norm_num
theorem six_steps : (11:ℚ)^6 / (720*10*9*8*7*6*5) < 1/14 := by norm_num

theorem large_tail {t : ℕ} (ht : 7 ≤ t) :
    2*(t+1)*9^t < 4^t*t.factorial := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [Nat.factorial_succ, pow_succ, pow_succ]
    have h₁ : 9*(t+2) ≤ 4*(t+1)*(t+1) := by nlinarith [Nat.zero_le (t*t)]
    have h₂ := Nat.mul_le_mul_right (2*9^t) h₁
    have h₃ := Nat.mul_lt_mul_of_pos_right ih (show 0 < 4*(t+1) by positivity)
    nlinarith only [h₂, h₃]

theorem safe_cut {α : Type*} [DecidableEq α] (internal forbidden : Finset α)
    (h : forbidden.card < internal.card) : ∃ c ∈ internal, c ∉ forbidden := by
  by_contra! h'
  exact (Nat.not_le_of_lt h) (Finset.card_le_card h')

#print axioms bad_length
#print axioms small_matching_margin
#print axioms five_steps
#print axioms six_steps
#print axioms large_tail
#print axioms safe_cut
end CosetSequencing
