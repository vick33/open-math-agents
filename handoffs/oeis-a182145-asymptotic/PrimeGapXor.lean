import Mathlib

open Finset
open scoped BigOperators

namespace PrimeGapXor

def localPenalty (p : ℕ) : ℚ := 1 - 1 / ((p:ℚ)^2 - 3*p + 3)
def penalty (t : ℕ) : ℚ := ∏ p ∈ t.primeFactors.erase 2, localPenalty p
def period (v : ℕ) : ℕ := 2 ^ (v.log2 + 1)
def score (v : ℕ) : ℚ :=
  (∑ a ∈ range (period v), penalty (Nat.dist (a ^^^ v) a)) / (period v : ℚ)

theorem shift_ne_zero (a : ℕ) {v : ℕ} (hv : v ≠ 0) : Nat.dist (a ^^^ v) a ≠ 0 := by
  intro h
  have he := Nat.eq_of_dist_eq_zero h
  have hx := congrArg (fun t => a ^^^ t) he
  simp [hv] at hx

theorem flip_one (a : ℕ) : a ^^^ 1 = a+1 ∨ a = (a ^^^ 1)+1 := by
  have hd : (a ^^^ 1)/2 = a/2 := by rw [Nat.xor_div_two]; simp
  have hm := Nat.xor_mod_two_pow (a:=a) (b:=1) (n:=1)
  simp only [pow_one, Nat.reduceMod] at hm
  have hw := Nat.div_add_mod (a ^^^ 1) 2
  have ha := Nat.div_add_mod a 2
  rcases Nat.mod_two_eq_zero_or_one a with h|h
  · have hh : (a ^^^ 1) % 2 = 1 := by rw [hm,h]; decide
    left
    omega
  · have hh : (a ^^^ 1) % 2 = 0 := by rw [hm,h]; decide
    right
    omega

theorem power_shift (a k : ℕ) : Nat.dist (a ^^^ 2^k) a = 2^k := by
  have hp : 0 < 2^k := by positivity
  have hm : (a ^^^ 2^k) % 2^k = a % 2^k := by rw [Nat.xor_mod_two_pow]; simp
  have hd : (a ^^^ 2^k) / 2^k = (a / 2^k) ^^^ 1 := by rw [Nat.xor_div_two_pow]; simp
  have hx := Nat.div_add_mod (a ^^^ 2^k) (2^k)
  have hy := Nat.div_add_mod a (2^k)
  rw [hm,hd] at hx
  rcases flip_one (a / 2^k) with h|h
  · rw [h,Nat.mul_add,Nat.mul_one] at hx
    rw [Nat.dist_eq_sub_of_le_right (by omega)]
    omega
  · rw [h,Nat.mul_add,Nat.mul_one] at hy
    rw [Nat.dist_eq_sub_of_le (by omega)]
    omega

lemma local_range {p : ℕ} (h : 3 ≤ p) : 0 < localPenalty p ∧ localPenalty p < 1 := by
  have hp : (3:ℚ) ≤ p := by exact_mod_cast h
  have hD : 1 < (p:ℚ)^2 - 3*p+3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show (0:ℚ) ≤ p by positivity)]
  unfold localPenalty
  constructor
  · have := (div_lt_one (by linarith : 0 < (p:ℚ)^2 - 3*p+3)).2 hD
    linarith
  · have := one_div_pos.mpr (by linarith : 0 < (p:ℚ)^2 - 3*p+3)
    linarith

lemma odd_prime {p t : ℕ} (h : p ∈ t.primeFactors.erase 2) : 3 ≤ p := by
  have hp := (Nat.mem_primeFactors.1 (mem_erase.1 h).2).1.two_le
  have hn := (mem_erase.1 h).1
  omega

lemma penalty_le_one (t : ℕ) : penalty t ≤ 1 :=
  prod_le_one (fun _ h => (local_range (odd_prime h)).1.le) (fun _ h => (local_range (odd_prime h)).2.le)

lemma penalty_power (k : ℕ) : penalty (2^k) = 1 := by
  cases k with
  | zero => simp [penalty]
  | succ k => simp [penalty,Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) Nat.prime_two]

lemma penalty_strict {v : ℕ} (hv : v ≠ 0) (hn : ¬∃ k : ℕ, v = 2^k) : penalty v < 1 := by
  have hex : (v.primeFactors.erase 2).Nonempty := by
    by_contra h
    apply hn
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd hv ?_⟩
    intro d hd hdiv
    by_contra hne
    exact h ⟨d,mem_erase.2 ⟨hne,Nat.mem_primeFactors.2 ⟨hd,hdiv,hv⟩⟩⟩
  have h := Finset.prod_lt_prod_of_nonempty (g:=fun _ => (1:ℚ))
    (fun p hp => (local_range (odd_prime hp)).1)
    (fun p hp => (local_range (odd_prime hp)).2) hex
  simpa [penalty] using h

theorem score_power (k : ℕ) : score (2^k) = 1 := by
  have hp : 0 < period (2^k) := by unfold period; positivity
  simp [score,power_shift,penalty_power,hp.ne']

theorem score_nonpower {v : ℕ} (hv : v ≠ 0) (hn : ¬∃ k : ℕ, v = 2^k) : score v < 1 := by
  have hp : 0 < period v := by unfold period; positivity
  apply (div_lt_iff₀ (by exact_mod_cast hp : (0:ℚ) < period v)).2
  have h := sum_lt_sum (s:=range (period v)) (g:=fun _ => (1:ℚ))
    (fun a _ => penalty_le_one (Nat.dist (a ^^^ v) a))
    (show ∃ a ∈ range (period v), penalty (Nat.dist (a ^^^ v) a) < 1 by
      exact ⟨0,mem_range.2 hp,by simpa [Nat.dist] using penalty_strict hv hn⟩)
  simpa using h

theorem score_30_lt_2 : score 30 < score 2 := by
  rw [show (2:ℕ) = 2^1 by decide, score_power]
  apply score_nonpower (by decide)
  rintro ⟨k,hk⟩
  have hd : 3 ∣ 2^k := hk ▸ (by decide : 3 ∣ 30)
  have := Nat.prime_three.dvd_of_dvd_pow hd
  norm_num at this

theorem score_30_exact : score 30 = 1096801 / 1286376 := by decide +kernel

/-- Writing y=x+a, the third endpoint is 2*y-x+c; this counts allowed (x,y). -/
def endpointCount {p : ℕ} [NeZero p] (c : ZMod p) : ℕ :=
  ∑ y ∈ (univ : Finset (ZMod p)).erase 0, ((univ.erase (0 : ZMod p)).erase (2*y+c)).card

theorem endpoint_count {p : ℕ} [Fact p.Prime] (hp : 2 < p) (c : ZMod p) :
    endpointCount c = (p-1)*(p-2) + (if c=0 then 0 else 1) := by
  have hp0 : 0 < p := by omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) hp) ((ZMod.natCast_eq_zero_iff 2 p).1 h)
  let s := (univ : Finset (ZMod p)).erase 0
  have hs : s.card = p-1 := by simp [s,card_erase_of_mem]
  have hrow (y : ZMod p) :
      (s.erase (2*y+c)).card = p-2 + (if y = -c/2 then 1 else 0) := by
    have hz : 2*y+c=0 ↔ y = -c/2 := by rw [eq_div_iff h2]; constructor <;> intro h <;> linear_combination h
    by_cases h : 2*y+c=0
    · rw [if_pos (hz.1 h), h, erase_eq_of_notMem (by simp [s]), hs]
      omega
    · rw [if_neg (fun h' => h (hz.2 h')), card_erase_of_mem (by simpa [s] using h), hs]
      omega
  change (∑ y ∈ s, (s.erase (2*y+c)).card) = _
  simp_rw [hrow,Finset.sum_add_distrib]
  simp only [sum_const, smul_eq_mul, hs, Finset.sum_ite_eq']
  by_cases hc : c=0
  · simp [hc,s]
  · have hh : -c/2 ≠ 0 := div_ne_zero (neg_ne_zero.2 hc) h2
    simp [hc,s,hh]

end PrimeGapXor
#print axioms PrimeGapXor.endpoint_count
#print axioms PrimeGapXor.score_30_exact
#print axioms PrimeGapXor.shift_ne_zero
#print axioms PrimeGapXor.power_shift
#print axioms PrimeGapXor.score_power
#print axioms PrimeGapXor.score_nonpower
#print axioms PrimeGapXor.score_30_lt_2