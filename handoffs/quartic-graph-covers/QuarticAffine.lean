import Mathlib
namespace QuarticAffine

def eval (x : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,r => r.testBit 0
  | n+1,r => eval x n r ^^ (r.testBit (n+1) && x n)

theorem eval_xor (x : ℕ → Bool) (n a b : ℕ) :
    eval x n (a ^^^ b) = (eval x n a ^^ eval x n b) := by
  induction n with
  | zero => exact Nat.testBit_xor _ _ _
  | succ n ih =>
    simp only [eval,ih,Nat.testBit_xor]
    cases eval x n a <;> cases eval x n b <;> cases a.testBit (n+1) <;>
      cases b.testBit (n+1) <;> cases x n <;> rfl

@[simp] theorem eval_zero (x : ℕ → Bool) (n : ℕ) : eval x n 0 = false := by
  induction n with | zero => rfl | succ n ih => simp [eval,ih]

@[simp] theorem eval_one (x : ℕ → Bool) (n : ℕ) : eval x n 1 = true := by
  induction n with | zero => rfl | succ n ih => simp [eval,ih,Nat.testBit_succ]

def combine : List ℕ → ℕ → ℕ
  | [],_ => 0
  | a::r,k => (if k.testBit 0 then a else 0) ^^^ combine r (k/2)

def holds (x : ℕ → Bool) (n : ℕ) (rows : List ℕ) := ∀ a ∈ rows, eval x n a = false

theorem combination (x : ℕ → Bool) (n : ℕ) (rows : List ℕ) (h : holds x n rows) (bits : ℕ) :
    eval x n (combine rows bits) = false := by
  induction rows generalizing bits with
  | nil => exact eval_zero .. 
  | cons a r ih =>
    have zero := h a (by simp)
    have tail : holds x n r := fun t ht => h t (by simp [ht])
    simp [combine,eval_xor,ih tail,zero,apply_ite]

inductive ProofTree
  | leaf (family : ℕ) (combinations : List ℕ)
  | split (row : ℕ) (whenZero whenOne : ProofTree)

def ProofTree.check (goals : List (List ℕ)) (facts : List ℕ) : ProofTree → Bool
  | .leaf i combinations => goals[i]? == some (combinations.map (combine facts))
  | .split row t f => t.check goals (row::facts) && f.check goals ((row ^^^ 1)::facts)

theorem ProofTree.sound (tree : ProofTree) (goals : List (List ℕ)) (facts : List ℕ)
    (x : ℕ → Bool) (n : ℕ) (verified : tree.check goals facts = true) (h : holds x n facts) :
    ∃ r ∈ goals, holds x n r := by
  induction tree generalizing facts with
  | leaf i comb =>
    have eq : goals[i]? = some (comb.map (combine facts)) := by simpa [check] using verified
    refine ⟨_,List.mem_of_getElem? eq,?_⟩
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact combination x n facts h b
  | split row t f ihr ihf =>
    simp only [check,Bool.and_eq_true] at verified
    obtain ⟨left,right⟩ := verified
    cases er : eval x n row with
    | false =>
      apply ihr _ left
      intro a ha; rcases List.mem_cons.mp ha with rfl|e
      · exact er
      · exact h a e
    | true =>
      apply ihf _ right
      intro a ha; rcases List.mem_cons.mp ha with rfl|e
      · simp [eval_xor,er]
      · exact h a e

end QuarticAffine

