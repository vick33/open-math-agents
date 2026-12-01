import Mathlib
open Finset
namespace ManyDigitPowers

/-- Two coordinates already separate any distinct power rows over the rationals. -/
theorem first_two_minor {i j : ℕ} (h : i ≠ j) :
    (1:ℚ)^i * 2^j - (1:ℚ)^j * 2^i ≠ 0 := by
  simp only [one_pow,one_mul,sub_ne_zero]
  intro hh
  exact h ((pow_right_injective₀ (a := (2:ℚ)) (by norm_num) (by norm_num) hh).symm)

/-- In ternary, freezing the digit-2 count leaves distinct forbidden digit-1
counts exactly when the slopes are distinct and the digit-2 count is nonzero. -/
theorem ternary_fiber {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (y : ZMod p) (hy : y ≠ 0) :
    (Finset.univ.filter (fun x : ZMod p => ∀ a ∈ A, x+a*y ≠ 0)).card = p-A.card := by
  classical
  let f (a : ZMod p) := -(a*y)
  have he : Finset.univ.filter (fun x : ZMod p => ∀ a ∈ A, x+a*y ≠ 0) = univ \ A.image f := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_image, not_exists,
      not_and, f, ne_eq]
    constructor
    · intro h a ha he
      apply h a ha
      rw [← he]
      simp
    · intro h a ha he
      apply h a ha
      linear_combination -he
  rw [he,card_sdiff]
  have hi : Function.Injective f := by
    intro a b h
    exact mul_right_cancel₀ hy (neg_injective h)
  simp [card_image_of_injective _ hi]

/-- Exact two-dimensional local factor; the slope set can have any cardinality. -/
theorem ternary_local_count {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (hA : A.Nonempty) :
    (∑ y : ZMod p, (Finset.univ.filter
      (fun x : ZMod p => ∀ a ∈ A, x+a*y ≠ 0)).card) =
      (p-1) * (p+1-A.card) := by
  classical
  have H (y : ZMod p) : (Finset.univ.filter (fun x : ZMod p => ∀ a ∈ A, x+a*y ≠ 0)).card =
    if y=0 then p-1 else p-A.card := by
    split_ifs with h
    · subst y
      have he : (univ.filter (fun x : ZMod p => ∀ a ∈ A, x+a*0 ≠ 0)) = univ.erase 0 := by
        ext x
        obtain ⟨a,ha⟩ := hA
        simp only [mem_filter, mem_univ, true_and, mul_zero, add_zero,mem_erase,and_true]
        exact ⟨fun hh => hh a ha, fun hh _ _ => hh⟩
      rw [he]
      simp
    · exact ternary_fiber A y h
  simp_rw [H]
  rw [Finset.sum_ite, Finset.filter_eq']
  simp only [mem_univ,if_true,sum_singleton]
  have hh : univ.filter (fun y : ZMod p => ¬ y=0) = univ.erase 0 := by ext; simp
  rw [hh]
  simp only [sum_const,card_erase_of_mem,mem_univ,card_univ,ZMod.card,nsmul_eq_mul]
  have hc : A.card ≤ p := by simpa using card_le_univ A
  have hp := (Fact.out : Nat.Prime p).pos
  have hz : p+1-A.card = (p-A.card)+1 := by omega
  rw [hz,mul_add,mul_one,add_comm]
  norm_cast

def powerSum (l : List ℕ) (k : ℕ) : ℕ := (l.map (· ^ k)).sum

theorem powerSum_cast_fermat {q : ℕ} [Fact q.Prime] (l : List ℕ) :
    (powerSum l q : ZMod q) = (l.sum : ZMod q) := by
  induction l with
  | nil => simp [powerSum]
  | cons a t ih => simpa [powerSum, Nat.cast_add, ZMod.pow_card] using ih

theorem powerSum_one (l : List ℕ) : powerSum l 1 = l.sum := by simp [powerSum]

theorem powerSum_mono (l : List ℕ) {k : ℕ} (hk : 0 < k) : l.sum ≤ powerSum l k := by
  induction l with
  | nil => simp [powerSum]
  | cons a t ih =>
    simp only [powerSum,List.map_cons,List.sum_cons] at *
    exact Nat.add_le_add (Nat.le_self_pow hk.ne' a) ih

theorem powerSum_strict (l : List ℕ) {k : ℕ} (hk : 1 < k) (h : ∃ a ∈ l, 1 < a) :
    l.sum < powerSum l k := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [powerSum,List.map_cons,List.sum_cons] at *
    obtain ⟨x,hx,hx1⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · have hlt : x^1 < x^k := Nat.pow_lt_pow_right hx1 hk
      simpa [powerSum] using Nat.add_lt_add_of_lt_of_le hlt (powerSum_mono t (by omega : 0<k))
    · exact Nat.add_lt_add_of_le_of_lt (Nat.le_self_pow (by omega) a) (ih ⟨x,hx,hx1⟩)

theorem first_fermat_obstruction (l : List ℕ) (hq : l.sum.Prime) (h : ∃ a ∈ l, 1 < a) :
    ¬ (powerSum l l.sum).Prime := by
  let _ : Fact l.sum.Prime := ⟨hq⟩
  have hc := powerSum_cast_fermat (q := l.sum) l
  have hd : l.sum ∣ powerSum l l.sum := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hc)
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with hh | hh
  · have := hq.one_lt
    omega
  · exact (powerSum_strict l hq.one_lt h).ne hh

theorem all_powers_prime_iff (l : List ℕ) :
    (∀ k : ℕ, 0 < k → (powerSum l k).Prime) ↔
      l.sum.Prime ∧ (∀ a ∈ l, a ≤ 1) := by
  constructor
  · intro h
    have hq : l.sum.Prime := by simpa [powerSum_one] using h 1 (by decide)
    refine ⟨hq,?_⟩
    intro a ha
    by_contra! hh
    exact first_fermat_obstruction l hq ⟨a,ha,hh⟩ (h l.sum hq.pos)
  · rintro ⟨hq,hl⟩ k hk
    have he : l.map (· ^ k) = l := by
      conv_rhs => rw [← List.map_id l]
      apply List.map_congr_left
      intro a ha
      have hh := hl a ha
      interval_cases a <;> simp [hk.ne']
    simpa [powerSum,he] using hq
end ManyDigitPowers
#print axioms ManyDigitPowers.first_two_minor
#print axioms ManyDigitPowers.ternary_fiber
#print axioms ManyDigitPowers.ternary_local_count
#print axioms ManyDigitPowers.powerSum_cast_fermat
#print axioms ManyDigitPowers.powerSum_one
#print axioms ManyDigitPowers.powerSum_mono
#print axioms ManyDigitPowers.powerSum_strict
#print axioms ManyDigitPowers.first_fermat_obstruction
#print axioms ManyDigitPowers.all_powers_prime_iff