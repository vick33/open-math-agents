import Mathlib

/-! Standalone definitions copied from the upstream OEIS A360659 statement. -/
namespace OMA.S_oeis_a360659

/-- The completely multiplicative extension of the signs `s` on primes, evaluated at `k`. -/
def val (s : ℕ → ℤ) (k : ℕ) : ℤ := ∏ p ∈ k.primeFactors, s p ^ (k.factorization p)

/-- The sum of the sign sequence of length `n` determined by `s`. -/
def S (s : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, val s k

/-- A360659(n): the minimum sum over all completely multiplicative sign sequences of length `n`. -/
noncomputable def a (n : ℕ) : ℤ :=
  sInf {v : ℤ | ∃ s : ℕ → ℤ, (∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1) ∧ S s n = v}

/-- Signs `+1` on the first `j` primes and `-1` on all other primes. -/
noncomputable def initSigns (j : ℕ) (p : ℕ) : ℤ := if p < Nat.nth Nat.Prime j then 1 else -1

end OMA.S_oeis_a360659

namespace OMA.SignMinimum

open OMA.S_oeis_a360659

def flip (s : ℕ → ℤ) (p : ℕ) (q : ℕ) : ℤ := if q = p then -s q else s q

theorem flip_admissible (s : ℕ → ℤ) (p : ℕ)
    (hs : ∀ q : ℕ, q.Prime → s q = 1 ∨ s q = -1) :
    ∀ q : ℕ, q.Prime → flip s p q = 1 ∨ flip s p q = -1 := by
  intro q hq
  by_cases e : q = p
  · subst q
    rcases hs p hq with h | h <;> simp [flip,h]
  · simpa [flip,e] using hs q hq

theorem val_flip (s : ℕ → ℤ) (p k : ℕ) :
    val (flip s p) k = (-1 : ℤ) ^ k.factorization p * val s k := by
  unfold val
  have h (q : ℕ) : flip s p q = (if q = p then -1 else 1) * s q := by
    by_cases h : q = p <;> simp [flip,h]
  simp_rw [h, mul_pow]
  rw [Finset.prod_mul_distrib]
  congr 1
  by_cases hp : p ∈ k.primeFactors
  · rw [Finset.prod_eq_single p]
    · simp
    · intro q hq hne
      simp [hne]
    · exact fun h => (h hp).elim
  · have hz : k.factorization p = 0 := by
      exact Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
    simp [hp,hz]

def oddLayer (s : ℕ → ℤ) (p n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, if Odd (k.factorization p) then val s k else 0

theorem sum_flip (s : ℕ → ℤ) (p n : ℕ) :
    S (flip s p) n = S s n - 2 * oddLayer s p n := by
  unfold S oddLayer
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [val_flip]
  rcases Nat.even_or_odd (k.factorization p) with he | ho
  · simp [he.neg_one_pow, Nat.not_odd_iff_even.mpr he]
  · simp [ho.neg_one_pow, ho]
    ring

theorem minimizing_layer_nonpos (n : ℕ) (s : ℕ → ℤ)
    (hmin : ∀ g : ℕ → ℤ, (∀ q : ℕ, q.Prime → g q = 1 ∨ g q = -1) → S s n ≤ S g n)
    (hs : ∀ q : ℕ, q.Prime → s q = 1 ∨ s q = -1) (p : ℕ) :
    oddLayer s p n ≤ 0 := by
  have h := hmin _ (flip_admissible s p hs)
  rw [sum_flip] at h
  omega

theorem val_prime_mul (s : ℕ → ℤ) {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    val s (k*p) = val s k * s p := by
  unfold val
  change (∏ q ∈ (k*p).primeFactors, (fun a e => s a ^ e) q ((k*p).factorization q)) = _
  rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.factorization_mul hk hp.ne_zero,
    Finsupp.prod_add_index' (fun a => pow_zero (s a)) (fun a b c => pow_add (s a) b c),
    Nat.prod_factorization_eq_prod_primeFactors, hp.factorization]
  simp

private theorem multiples_sum {M : Type*} [AddCommMonoid M] (F : ℕ → M)
    (n p : ℕ) (hp : 0 < p) :
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => p ∣ k), F k =
      ∑ m ∈ Finset.Icc 1 (n/p), F (m*p) := by
  refine Finset.sum_bij' (fun k _ => k/p) (fun m _ => m*p) ?_ ?_ ?_ ?_ (fun k hk => ?_)
  · intro k hk
    obtain ⟨hk, hdk⟩ := Finset.mem_filter.mp hk
    have := Finset.mem_Icc.mp hk
    have hkp := Nat.le_of_dvd (by omega : 0 < k) hdk
    exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp).mpr (by simpa using hkp),
      Nat.div_le_div_right this.2⟩
  · intro m hm
    have h := Finset.mem_Icc.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨by nlinarith [h.1], (Nat.le_div_iff_mul_le hp).mp h.2⟩,dvd_mul_left _ _⟩
  · intro k hk
    exact Nat.div_mul_cancel (Finset.mem_filter.mp hk).2
  · intro m hm
    exact Nat.mul_div_cancel _ hp
  · rw [Nat.div_mul_cancel (Finset.mem_filter.mp hk).2]

theorem oddLayer_recurrence (s : ℕ → ℤ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    oddLayer s p n = s p * (S s (n/p) - oddLayer s p (n/p)) := by
  let F := fun k : ℕ => if Odd (k.factorization p) then val s k else 0
  have hide : oddLayer s p n = ∑ k ∈ (Finset.Icc 1 n).filter (fun k => p ∣ k), F k := by
    unfold oddLayer
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases h : p ∣ k
    · simp [h,F]
    · simp [h,F,Nat.factorization_eq_zero_of_not_dvd h]
  rw [hide, multiples_sum _ _ _ hp.pos]
  unfold S oddLayer
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hpos := (Finset.mem_Icc.mp hm).1
  have hm0 : m ≠ 0 := by omega
  simp only [F, Nat.factorization_mul hm0 hp.ne_zero, Finsupp.add_apply,
    hp.factorization_self, Nat.odd_add_one, val_prime_mul s hp hm0]
  by_cases h : Odd (m.factorization p) <;> simp [h,mul_comm]

theorem val_abs (s : ℕ → ℤ) (hs : ∀ q : ℕ, q.Prime → s q = 1 ∨ s q = -1) (k : ℕ) :
    |val s k| = 1 := by
  rw [val, Finset.abs_prod]
  apply Finset.prod_eq_one
  intro q hq
  rcases hs q (Nat.prime_of_mem_primeFactors hq) with h | h <;> simp [abs_pow,h]

theorem oddLayer_bound (s : ℕ → ℤ) (hs : ∀ q : ℕ, q.Prime → s q = 1 ∨ s q = -1)
    {p : ℕ} (hp : p.Prime) (n : ℕ) : |oddLayer s p n| ≤ (n / p : ℕ) := by
  unfold oddLayer
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 n, (if p ∣ k then (1:ℤ) else 0) := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases h : p ∣ k
      · by_cases o : Odd (k.factorization p) <;> simp [h,o,val_abs s hs]
      · simp [h,Nat.factorization_eq_zero_of_not_dvd h]
    _ = _ := by
      rw [← Finset.sum_filter, multiples_sum _ _ _ hp.pos]
      simp

theorem prime_sign_constraint (n : ℕ) (s : ℕ → ℤ)
    (hs : ∀ q : ℕ, q.Prime → s q = 1 ∨ s q = -1)
    (hmin : ∀ g : ℕ → ℤ, (∀ q : ℕ, q.Prime → g q = 1 ∨ g q = -1) → S s n ≤ S g n)
    {p : ℕ} (hp : p.Prime) : s p * S s (n/p) ≤ (n / p^2 : ℕ) := by
  have h := minimizing_layer_nonpos n s hmin hs p
  rw [oddLayer_recurrence s hp] at h
  have h' := oddLayer_bound s hs hp (n/p)
  rw [Nat.div_div_eq_div_mul, ← pow_two] at h'
  rw [abs_le] at h'
  rcases hs p hp with hsign | hsign <;> rw [hsign] at h ⊢ <;> linarith

end OMA.SignMinimum
