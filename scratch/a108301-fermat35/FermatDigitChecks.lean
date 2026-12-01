import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Digits.Lemmas

namespace OMA.FermatDigitLength

open Real
open scoped BigOperators

private theorem log_two_bounds :
    (69314718055994/100000000000000 : ℝ) < log 2 ∧
    log 2 < 69314718055995/100000000000000 := by
  have lower := Real.sum_range_le_log_div (x:=1/3) (by norm_num) (by norm_num) 18
  have upper := Real.log_div_le_sum_range_add (x:=1/3) (by norm_num) (by norm_num) 18
  norm_num [Finset.sum_range_succ] at lower upper
  constructor <;> linarith

private theorem log_five_quarters_bounds :
    (22314355131420/100000000000000 : ℝ) < log (5/4) ∧
    log (5/4) < 22314355131422/100000000000000 := by
  have lower := Real.sum_range_le_log_div (x:=1/9) (by norm_num) (by norm_num) 10
  have upper := Real.log_div_le_sum_range_add (x:=1/9) (by norm_num) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at lower upper
  constructor <;> linarith

private theorem log_ten_bounds :
    (230258509299402/100000000000000 : ℝ) < log 10 ∧
    log 10 < 230258509299407/100000000000000 := by
  obtain ⟨a,b⟩ := log_two_bounds
  obtain ⟨c,d⟩ := log_five_quarters_bounds
  rw [show (10:ℝ) = 2^3*(5/4) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  constructor <;> linarith

/-- Exact decimal length from certified bounds on the logarithm of the
power of two. Both integral powers in the upper bound are even, so
adding one cannot increase the certified decimal length. -/
theorem length_of_log_bounds (n k : ℕ)
    (lo : (k : ℝ)*log 10 ≤ ((2^n : ℕ) : ℝ)*log 2)
    (hi : ((k+1 : ℕ) : ℝ)*log 10 > ((2^n : ℕ) : ℝ)*log 2) :
    (Nat.digits 10 ((2:ℕ)^((2:ℕ)^n)+1)).length = k+1 := by
  have lower : (10:ℕ)^k ≤ (2:ℕ)^((2:ℕ)^n) := by
    have H : (10:ℝ)^k ≤ (2:ℝ)^((2:ℕ)^n) :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp (by simpa [Real.log_pow] using lo)
    exact_mod_cast H
  have upper : (2:ℕ)^((2:ℕ)^n) < (10:ℕ)^(k+1) := by
    have H : (2:ℝ)^((2:ℕ)^n) < (10:ℝ)^(k+1) :=
      (Real.log_lt_log_iff (by positivity) (by positivity)).mp (by simpa [Real.log_pow] using hi)
    exact_mod_cast H
  have even_pow {a e : ℕ} (a0 : a % 2 = 0) (e0 : 0 < e) : a^e % 2 = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e0.ne'
    rw [pow_succ,Nat.mul_mod,a0,Nat.mul_zero,Nat.zero_mod]
  have e1 : (2:ℕ)^((2:ℕ)^n)%2 = 0 := even_pow (by decide) (by positivity)
  have e2 : (10:ℕ)^(k+1)%2 = 0 := even_pow (by decide) (by omega)
  have upper' : (2:ℕ)^((2:ℕ)^n)+1 < (10:ℕ)^(k+1) := by omega
  apply le_antisymm ((Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr upper')
  exact Nat.succ_le_of_lt ((Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr
    (lower.trans (Nat.le_succ _)))

/-- The first unexamined Fermat number at the start of the streamed scan. -/
theorem length_35 :
    (Nat.digits 10 ((2:ℕ)^((2:ℕ)^35)+1)).length = 10343311892 := by
  refine length_of_log_bounds 35 10343311891 ?_ ?_
  · have a := mul_lt_mul_of_pos_left log_two_bounds.1 (by norm_num :
      (0:ℝ) < ((2^35 : ℕ) : ℝ))
    have b := mul_lt_mul_of_pos_left log_ten_bounds.2 (by norm_num :
      (0:ℝ) < (10343311891:ℕ))
    norm_num at a b ⊢
    linarith
  · have a := mul_lt_mul_of_pos_left log_two_bounds.2 (by norm_num :
      (0:ℝ) < ((2^35 : ℕ) : ℝ))
    have b := mul_lt_mul_of_pos_left log_ten_bounds.1 (by norm_num :
      (0:ℝ) < (10343311892:ℕ))
    norm_num at a b ⊢
    linarith

set_option maxHeartbeats 1500000 in
private theorem log_two_tight :
    (6931471805599453094172321214581765680755001343602/10000000000000000000000000000000000000000000000000 : ℝ) < log 2 ∧
    log 2 < 6931471805599453094172321214581765680755001343603/10000000000000000000000000000000000000000000000000 := by
  have lower := Real.sum_range_le_log_div (x:=1/3) (by norm_num) (by norm_num) 55
  have upper := Real.log_div_le_sum_range_add (x:=1/3) (by norm_num) (by norm_num) 55
  norm_num [Finset.sum_range_succ] at lower upper
  constructor <;> linarith

set_option maxHeartbeats 1500000 in
private theorem log_five_quarters_tight :
    (2231435513142097557662950903098345033746010855480/10000000000000000000000000000000000000000000000000 : ℝ) < log (5/4) ∧
    log (5/4) < 2231435513142097557662950903098345033746010855481/10000000000000000000000000000000000000000000000000 := by
  have lower := Real.sum_range_le_log_div (x:=1/9) (by norm_num) (by norm_num) 30
  have upper := Real.log_div_le_sum_range_add (x:=1/9) (by norm_num) (by norm_num) 30
  norm_num [Finset.sum_range_succ] at lower upper
  constructor <;> linarith

private theorem log_ten_tight :
    (23025850929940456840179914546843642076011014886286/10000000000000000000000000000000000000000000000000 : ℝ) < log 10 ∧
    log 10 < 23025850929940456840179914546843642076011014886290/10000000000000000000000000000000000000000000000000 := by
  obtain ⟨a,b⟩ := log_two_tight
  obtain ⟨c,d⟩ := log_five_quarters_tight
  rw [show (10:ℝ) = 2^3*(5/4) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  constructor <;> linarith

private theorem log_mantissa_upper :
    log (86013834471051456051919251434241/(2:ℝ)^106) <
      (58459799725595979186503793815626579/1000000000000000000000000000000000000 : ℝ) := by
  set x : ℝ := (86013834471051456051919251434241-2^106)/(86013834471051456051919251434241+2^106)
  have x0 : 0 ≤ x := by norm_num [x]
  have x1 : x < 1 := by norm_num [x]
  have h := Real.log_div_le_sum_range_add x0 x1 18
  rw [show (1+x)/(1-x)=86013834471051456051919251434241/(2:ℝ)^106 by norm_num [x]] at h
  norm_num [x,Finset.sum_range_succ] at h ⊢
  linarith

private theorem log_next_mantissa_lower :
    (58459799725595979186503793815638204/1000000000000000000000000000000000000 : ℝ) <
      log (86013834471051456051919251434242/(2:ℝ)^106) := by
  set x : ℝ := (86013834471051456051919251434242-2^106)/(86013834471051456051919251434242+2^106)
  have x0 : 0 ≤ x := by norm_num [x]
  have x1 : x < 1 := by norm_num [x]
  have h := Real.sum_range_le_log_div x0 x1 18
  rw [show (1+x)/(1-x)=86013834471051456051919251434242/(2:ℝ)^106 by norm_num [x]] at h
  norm_num [x,Finset.sum_range_succ] at h ⊢
  linarith

private theorem mod2_pow {a e : ℕ} (a0 : a % 2 = 0) (e0 : 0 < e) : a^e % 2 = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e0.ne'
  rw [pow_succ,Nat.mul_mod,a0,Nat.mul_zero,Nat.zero_mod]

/-- Comparison of logarithms certifies a leading block without expansion. -/
theorem leading_of_log_bounds (n k p : ℕ) (hk : 0 < k) (hp : 0 < p)
    (lo : log (p:ℝ)+(k:ℝ)*log 10 ≤ ((2^n : ℕ) : ℝ)*log 2)
    (hi : ((2^n : ℕ) : ℝ)*log 2 < log ((p+1:ℕ):ℝ)+(k:ℝ)*log 10) :
    ((2:ℕ)^((2:ℕ)^n)+1)/10^k = p := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have lower : p*(10:ℕ)^k ≤ (2:ℕ)^((2:ℕ)^n) := by
    have H : (p:ℝ)*(10:ℝ)^k ≤ (2:ℝ)^((2:ℕ)^n) := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rwa [Real.log_mul hpR.ne' (by positivity),Real.log_pow,Real.log_pow]
    exact_mod_cast H
  have upper : (2:ℕ)^((2:ℕ)^n) < (p+1)*(10:ℕ)^k := by
    have H : (2:ℝ)^((2:ℕ)^n) < ((p+1:ℕ):ℝ)*(10:ℝ)^k := by
      apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rwa [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    exact_mod_cast H
  have e1 : (2:ℕ)^((2:ℕ)^n)%2 = 0 := mod2_pow (by decide) (by positivity)
  have e2 : ((p+1)*(10:ℕ)^k)%2 = 0 := by
    rw [Nat.mul_mod,mod2_pow (by decide) hk,Nat.mul_zero,Nat.zero_mod]
  have upper' : (2:ℕ)^((2:ℕ)^n)+1 < (p+1)*(10:ℕ)^k := by omega
  have denpos : 0 < (10:ℕ)^k := by positivity
  apply le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul denpos).mpr upper')
  · exact (Nat.le_div_iff_mul_le denpos).mpr (lower.trans (Nat.le_succ _))

private theorem log_split (p : ℕ) (hp : 0<p) :
    log (p:ℝ) = 106*log 2 + log ((p:ℝ)/(2:ℝ)^106) := by
  have h : (0:ℝ) < p := by exact_mod_cast hp
  rw [Real.log_div h.ne' (by positivity),Real.log_pow]
  norm_num

/-- The first 32 digits of the integer in the n=35 Fermat scan. -/
theorem leading_35 :
    ((2:ℕ)^((2:ℕ)^35)+1)/10^10343311860 = 86013834471051456051919251434241 := by
  refine leading_of_log_bounds 35 10343311860 86013834471051456051919251434241 (by decide) (by decide) ?_ ?_
  · rw [log_split _ (by decide)]
    have a := mul_lt_mul_of_pos_left log_two_tight.1 (by norm_num :
      (0:ℝ) < ((2^35 : ℕ) : ℝ)-106)
    have b := mul_lt_mul_of_pos_left log_ten_tight.2 (by norm_num :
      (0:ℝ) < (10343311860:ℕ))
    have c := log_mantissa_upper
    norm_num at a b c ⊢
    linarith
  · rw [log_split _ (by decide)]
    have a := mul_lt_mul_of_pos_left log_two_tight.2 (by norm_num :
      (0:ℝ) < ((2^35 : ℕ) : ℝ)-106)
    have b := mul_lt_mul_of_pos_left log_ten_tight.1 (by norm_num :
      (0:ℝ) < (10343311860:ℕ))
    have c := log_next_mantissa_lower
    norm_num at a b c ⊢
    linarith

def fermatPowerMod (q : ℕ) : ℕ → ℕ
  | 0 => 2 % q
  | n+1 => (fermatPowerMod q n * fermatPowerMod q n) % q

theorem fermatPowerMod_eq (q n : ℕ) :
    fermatPowerMod q n = (2:ℕ)^((2:ℕ)^n) % q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fermatPowerMod,ih,pow_succ (2:ℕ) n,pow_mul,pow_two]
    exact (Nat.mul_mod _ _ _).symm

/-- The last 32 digits of the integer in the n=35 Fermat scan. -/
theorem trailing_35 :
    ((2:ℕ)^((2:ℕ)^35)+1) % 10^32 = 97171350848831200380341354233857 := by
  rw [Nat.add_mod, ← fermatPowerMod_eq]
  decide

end OMA.FermatDigitLength

#print axioms OMA.FermatDigitLength.length_of_log_bounds
#print axioms OMA.FermatDigitLength.length_35
#print axioms OMA.FermatDigitLength.leading_35
#print axioms OMA.FermatDigitLength.trailing_35

