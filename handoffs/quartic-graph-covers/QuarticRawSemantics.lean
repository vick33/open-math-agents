import QuarticAffine
namespace QuarticAffine
theorem single_edge_variable (s : ℕ → Bool) (n i : ℕ) :
    eval s n (2^(i+1)) = (if i<n then s i else false) := by
  induction n with
  | zero => simp [eval, Nat.testBit_two_pow]
  | succ n ih =>
    by_cases e : i=n
    · subst i; simp [eval,ih,Nat.testBit_two_pow]
    · have h : (i<n+1) ↔ (i<n) := by omega
      simp [eval,ih,Nat.testBit_two_pow,e,h]
#print axioms single_edge_variable
end QuarticAffine

