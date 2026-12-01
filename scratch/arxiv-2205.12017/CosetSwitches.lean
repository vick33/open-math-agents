import Mathlib

/-! Local switches on two neighboring labels, and Hall obstructions for at most three lists. -/
namespace CosetSwitches

variable {G : Type*} [AddCommGroup G]
theorem only_middle_changes (u v : List G) (a b : G) (i : ℕ) (h : i ≠ u.length+1) :
    ((u++a::b::v).take i).sum = ((u++b::a::v).take i).sum := by
  by_cases hs : i ≤ u.length
  · rw [List.take_append_of_le_length hs, List.take_append_of_le_length hs]
  obtain ⟨j,rfl⟩ : ∃ j, i=u.length+2+j := ⟨i-u.length-2,by omega⟩
  have hp : u.length ≤ u.length+2+j := by omega
  have he : u.length+2+j-u.length = j+2 := by omega
  simp [List.take_append, List.take_of_length_le hp,he,add_left_comm]

theorem middle_difference (u v : List G) (a b : G) :
    ((u++b::a::v).take (u.length+1)).sum - ((u++a::b::v).take (u.length+1)).sum = b-a := by
  simp [List.take_append,List.take_of_length_le (show u.length ≤ u.length+1 by omega)]

private def Pick3 {α : Type*} (a b c d e f : α) : Prop :=
  (a≠c ∧ a≠e ∧ c≠e) ∨ (a≠c ∧ a≠f ∧ c≠f) ∨
  (a≠d ∧ a≠e ∧ d≠e) ∨ (a≠d ∧ a≠f ∧ d≠f) ∨
  (b≠c ∧ b≠e ∧ c≠e) ∨ (b≠c ∧ b≠f ∧ c≠f) ∨
  (b≠d ∧ b≠e ∧ d≠e) ∨ (b≠d ∧ b≠f ∧ d≠f)

theorem failed_three {α : Type*} {a b c d e f : α} (h₁ : a≠b) (h₂ : c≠d) (h₃ : e≠f)
    (h : ¬Pick3 a b c d e f) :
    ((c=a ∧ d=b) ∨ (c=b ∧ d=a)) ∧ ((e=a ∧ f=b) ∨ (e=b ∧ f=a)) := by
  unfold Pick3 at h
  grind

private def Pick2 {α : Type*} (h : α → Prop) (a b c d : α) : Prop :=
  (h a ∧ h c ∧ a≠c) ∨ (h a ∧ h d ∧ a≠d) ∨
  (h b ∧ h c ∧ b≠c) ∨ (h b ∧ h d ∧ b≠d)

theorem failed_root {α : Type*} {a b c d z : α} (h₁ : a≠b) (h₂ : c≠d)
    (h : ¬Pick2 (·≠z) a b c d) :
    ((c=a ∧ d=b) ∨ (c=b ∧ d=a)) ∧ (a=z ∨ b=z) := by
  unfold Pick2 at h
  grind

private def SamePair {α : Type*} (a b c d : α) : Prop :=
  (a=c ∧ b=d) ∨ (a=d ∧ b=c)

theorem failed_two_roots {α : Type*} {a b c d z w : α} (h₁ : a≠b) (h₂ : c≠d)
    (h : ¬Pick2 (fun x => x≠z ∧ x≠w) a b c d) :
    SamePair a b z w ∨ SamePair c d z w ∨
    (SamePair a b c d ∧ (a=z ∨ a=w ∨ b=z ∨ b=w)) ∨
    (∃ v, (SamePair a b z v ∧ SamePair c d v w) ∨
          (SamePair c d z v ∧ SamePair a b v w)) := by
  unfold Pick2 at h
  by_contra! h'
  obtain ⟨h₃,h₄,h₅,h₆⟩ := h'
  have ha := h₆ a
  have hb := h₆ b
  have hc := h₆ c
  have hd := h₆ d
  unfold SamePair at *
  grind

#print axioms only_middle_changes
#print axioms middle_difference
#print axioms failed_three
#print axioms failed_root
#print axioms failed_two_roots
end CosetSwitches
