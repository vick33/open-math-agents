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

theorem paired_reciprocal (a b z : ℚ) (ha : 0 < a) (hb : 2*a < b)
    (hz : 0 ≤ z) (hz' : z ≤ 2*a) :
    1/(b-z) + 1/(b-2*a+z) ≤ 1/b + 1/(b-2*a) := by
  have h₀ : 0 < b := by linarith
  have h₁ : 0 < b-z := by linarith
  have h₂ : 0 < b-2*a+z := by linarith
  have h₃ : 0 < b-2*a := by linarith
  rw [div_add_div _ _ h₁.ne' h₂.ne', div_add_div _ _ h₀.ne' h₃.ne']
  have he : 1*(b-2*a+z)+(b-z)*1 = 1*(b-2*a)+b*1 := by ring
  rw [he]
  apply div_le_div_of_nonneg_left (by linarith) (mul_pos h₀ h₃)
  nlinarith [mul_nonneg hz (sub_nonneg.mpr hz')]

theorem cluster_ratio (r : ℚ) (hr : 5 ≤ r) :
    r*(r+1)/((r-1)^2*(r-3)) ≤ 15/16 := by
  have h₁ : r/(r-1) ≤ 5/4 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have h₂ : (r+1)/(r-1) ≤ 6/4 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have h₃ : 1/(r-3) ≤ 1/2 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  calc
    _ = r/(r-1) * ((r+1)/(r-1)) * (1/(r-3)) := by field_simp [show r-1 ≠ 0 by linarith, show r-3 ≠ 0 by linarith]
    _ ≤ (5/4)*(6/4)*(1/2) := by
      have h₄ : 0 ≤ (r+1)/(r-1) := div_nonneg (by linarith) (by linarith)
      have h₅ : 0 ≤ 1/(r-3) := div_nonneg (by norm_num) (by linarith)
      exact mul_le_mul (mul_le_mul h₁ h₂ h₄ (by norm_num)) h₃ h₅ (by norm_num)
    _ = _ := by norm_num

#print axioms paired_reciprocal
#print axioms cluster_ratio

#print axioms bad_length
#print axioms small_matching_margin
#print axioms five_steps
#print axioms six_steps
#print axioms large_tail
#print axioms safe_cut
end CosetSequencing
