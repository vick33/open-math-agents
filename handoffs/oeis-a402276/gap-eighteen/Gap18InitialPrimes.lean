import Mathlib
namespace Gap18InitialPrimes
/-- The gap after 887 separates primes at most 815 from primes at least 907. -/
theorem first_component_break : Nat.Prime 887 ∧ Nat.Prime 907 ∧
    ∀ n : ℕ, 887 < n → n < 907 → ¬n.Prime := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n hn hm
  interval_cases n <;> norm_num
end Gap18InitialPrimes
#print axioms Gap18InitialPrimes.first_component_break
