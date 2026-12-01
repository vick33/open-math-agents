import FormalConjectures.OEIS.«108301»
import Mathlib.Data.Nat.Digits.Div
/-! Exact decimal splitting identities for the Fermat-number digit sum. -/

namespace OMA.FermatDigitTree

/-- Padding a decimal block below the splitting radix contributes zero to
the digit sum, including when either block is zero. -/
theorem sum_append (width hi lo : ℕ) (hlo : lo < 10^width) :
    (Nat.digits 10 (hi * 10^width + lo)).sum =
      (Nat.digits 10 hi).sum + (Nat.digits 10 lo).sum := by
  by_cases hh : hi = 0
  · simp [hh]
  have hw : (Nat.digits 10 lo).length ≤ width :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr hlo
  have he := Nat.digits_append_zeroes_append_digits
    (b := 10) (k := width - (Nat.digits 10 lo).length)
    (m := hi) (n := lo) (by decide) (Nat.pos_of_ne_zero hh)
  rw [Nat.add_sub_cancel' hw] at he
  rw [mul_comm hi, add_comm _ lo, ← he]
  simp [Nat.add_comm]

/-- At every internal node the Euclidean remainder fits in its allotted
decimal width, so the two child sums add to the parent sum. -/
theorem sum_divmod (width number : ℕ) :
    (Nat.digits 10 number).sum =
      (Nat.digits 10 (number / 10^width)).sum +
      (Nat.digits 10 (number % 10^width)).sum := by
  have hradix : 0 < (10 : ℕ)^width := by positivity
  convert sum_append width (number / 10^width) (number % 10^width)
    (Nat.mod_lt _ hradix) using 2
  exact congrArg (Nat.digits 10) (Nat.div_add_mod' number (10^width)).symm

/-- Radix values for a balanced decimal conversion, from highest to lowest.
The leaf width controls the smallest balanced split. -/
def radices (leafWidth : ℕ) : ℕ → List ℕ
  | 0 => []
  | depth + 1 => 10^(leafWidth * 2^depth) :: radices leafWidth depth

/-- The arithmetic digit sum of a balanced tree of decimal remainders.
The order of traversing the two children is immaterial for the sum. -/
def splitSum : List ℕ → ℕ → ℕ
  | [], n => (Nat.digits 10 n).sum
  | radix :: rest, n => splitSum rest (n / radix) + splitSum rest (n % radix)

theorem splitSum_radices (leafWidth depth number : ℕ) :
    splitSum (radices leafWidth depth) number = (Nat.digits 10 number).sum := by
  induction depth generalizing number with
  | zero => rfl
  | succ depth ih =>
    simp only [radices, splitSum, ih]
    exact (sum_divmod (leafWidth * 2^depth) number).symm

theorem fermatSum (leafWidth depth n : ℕ) :
    splitSum (radices leafWidth depth) ((2 : ℕ)^((2 : ℕ)^n)+1) = OeisA108301.a n :=
  splitSum_radices _ _ _

/-- For every positive index the decimal digit sum is 8 modulo 9 at even
indices, and 5 modulo 9 at odd indices. -/
theorem fermatSum_mod_nine (n : ℕ) (hn : 0 < n) :
    OeisA108301.a n % 9 = if n % 2 = 0 then 8 else 5 := by
  have hpower : ∀ j : ℕ,
      (2 : ℕ)^((2 : ℕ)^(j + 1)) % 9 = if (j + 1) % 2 = 0 then 7 else 4 := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show j + 1 + 1 = (j + 1) + 1 by rfl, pow_succ (2 : ℕ) (j + 1), pow_mul]
      rw [pow_two, Nat.mul_mod, ih]
      by_cases hj : (j + 1) % 2 = 0
      · have hk : (j + 1 + 1) % 2 ≠ 0 := by omega
        norm_num [hj, hk]
      · have hk : (j + 1 + 1) % 2 = 0 := by omega
        norm_num [hj, hk]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [OeisA108301.a, ← Nat.modEq_nine_digits_sum]
  change ((2:ℕ)^((2:ℕ)^(j+1))+1) % 9 = _
  rw [Nat.add_mod, hpower]
  split <;> decide

#print axioms OMA.FermatDigitTree.sum_divmod
#print axioms OMA.FermatDigitTree.fermatSum
#print axioms OMA.FermatDigitTree.fermatSum_mod_nine

