import Mathlib

/-!
Structural obstructions for prime Fibonacci differences (MathOverflow 441001).
Sources: https://mathoverflow.net/questions/441001 and desk notes #650590 and #710619.
The recurrence-state argument applies to every arithmetic progression of indices.
-/

namespace OMA.FibonacciPrimeDifferences

def gap (m n : ℕ) : ℕ := Nat.fib (m + n) - Nat.fib n

theorem fib_le_shift (m n : ℕ) : Nat.fib n ≤ Nat.fib (m + n) :=
  Nat.fib_mono (Nat.le_add_left _ _)

theorem gap_succ_succ (m n : ℕ) : gap m (n + 2) = gap m n + gap m (n + 1) := by
  have h₀ := fib_le_shift m n
  have h₁ := fib_le_shift m (n + 1)
  unfold gap
  rw [← Nat.add_assoc, Nat.fib_add_two, Nat.fib_add_two, Nat.add_assoc]
  omega

theorem gap_lower {m n : ℕ} (hm : 4 < m) (hn : 0 < n) :
    2 < gap m n := by
  have h₁ := Nat.fib_mono (show n + 4 ≤ m + n by omega)
  have h₂ := Nat.fib_mono (show n ≤ n + 2 by omega)
  have h₃ := Nat.fib_mono (show 4 ≤ n + 3 by omega)
  change 3 ≤ Nat.fib (n + 3) at h₃
  have hsum : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) :=
    Nat.fib_add_two (n := n + 2)
  unfold gap
  omega

theorem gap_pos {m : ℕ} (hm : 4 < m) (n : ℕ) : 0 < gap m n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gap, Nat.fib_pos.mpr (by omega : 0 < m)]
  · exact lt_trans (by decide : 0 < 2) (gap_lower hm hn)

theorem gap_strictMono {m : ℕ} (hm : 4 < m) : StrictMono (gap m) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero =>
    have h₁ : 2 ≤ Nat.fib (m - 1) :=
      (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono (by omega))
    have h₂ := Nat.fib_add_one (n := m) (by omega : m ≠ 0)
    simp only [gap, Nat.add_zero, Nat.zero_add, Nat.fib_zero, Nat.sub_zero, Nat.fib_one]
    omega
  | succ n =>
    have he : n + 1 + 1 = n + 2 := by omega
    rw [he, gap_succ_succ]
    have := gap_pos hm n
    omega

private def companion (R : Type*) [AddCommGroup R] : Equiv.Perm (R × R) where
  toFun p := (p.2, p.1 + p.2)
  invFun p := (p.2 - p.1, p.1)
  left_inv p := by simp
  right_inv p := by simp

private theorem cast_gap (m n : ℕ) : (gap m n : ℤ) = Nat.fib (m + n) - Nat.fib n :=
  Nat.cast_sub (fib_le_shift m n)

/-- The extension of the difference sequence to negative indices. -/
def gapInt (m n : ℤ) : ℤ := Int.fib (m + n) - Int.fib n

theorem gapInt_succ_succ (m n : ℤ) :
    gapInt m (n + 2) = gapInt m n + gapInt m (n + 1) := by
  unfold gapInt
  rw [← add_assoc, Int.fib_add_two, Int.fib_add_two, add_assoc]
  ring

theorem cast_gap_eq_gapInt (m n : ℕ) : (gap m n : ℤ) = gapInt m n := by
  rw [cast_gap, gapInt, ← Nat.cast_add, Int.fib_natCast, Int.fib_natCast]

private theorem recurrence_period_int {R : Type*} [AddCommGroup R] [Finite R]
    (a : ℤ → R) (step : ∀ n, a (n + 2) = a n + a (n + 1)) :
    ∃ T : ℕ, 0 < T ∧ Function.Periodic a (T : ℤ) := by
  classical
  let c := companion R
  let state := fun n => (a n, a (n + 1))
  have hs : ∀ (n : ℤ) (k : ℕ), (c ^ k) (state n) = state (n + (k : ℤ)) := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.cast_succ, ← add_assoc]
      change (a (n + (k : ℤ) + 1), a (n + (k : ℤ)) + a (n + (k : ℤ) + 1)) =
        (a (n + (k : ℤ) + 1), a (n + (k : ℤ) + 1 + 1))
      rw [← step, add_assoc (n + (k : ℤ)), (show (1 : ℤ) + 1 = 2 by decide)]
  refine ⟨orderOf c, orderOf_pos c, fun n => ?_⟩
  have h := hs n (orderOf c)
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at h
  exact (congrArg Prod.fst h).symm

theorem gap_period_mod (m M : ℕ) (hM : 0 < M) :
    ∃ T : ℕ, 0 < T ∧ ∀ n : ℕ, gap m n ≡ gap m (n + T) [MOD M] := by
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨T, hp, hT⟩ := recurrence_period_int (R := ZMod M) (fun n => gapInt m n) (by
    intro n
    rw [gapInt_succ_succ, Int.cast_add])
  have cast (n : ℕ) : (gap m n : ZMod M) = (gapInt m n : ZMod M) := by
    rw [← Int.cast_natCast, cast_gap_eq_gapInt]
  refine ⟨T, hp, fun n => (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [cast n, cast (n + T), Nat.cast_add]
  exact (hT n).symm

theorem new_prime_divisor_in_progression {m r d : ℕ} (hm : 4 < m) (hd : 0 < d)
    (excluded : Finset ℕ) :
    ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ p ∉ excluded ∧ p ∣ gap m (r + d * k) := by
  let S := excluded.filter Nat.Prime
  let B := ∏ p ∈ S, p
  have hB : 0 < B := by
    apply Finset.prod_pos
    intro p hp
    exact (Finset.mem_filter.mp hp).2.pos
  let a := gap m r
  have ha : 0 < a := gap_pos hm r
  obtain ⟨T, hT, hper⟩ := gap_period_mod m (a * B) (Nat.mul_pos ha hB)
  have hstep : Function.Periodic (fun n => (gap m n) % (a * B)) T :=
    fun n => (hper n).symm
  have hbig := hstep.nat_mul d r
  change gap m (r + d * T) % (a * B) = a % (a * B) at hbig
  have hlt : a < gap m (r + d * T) :=
    gap_strictMono hm (by have := Nat.mul_pos hd hT; omega)
  have hcong : a ≡ gap m (r + d * T) [MOD a * B] := hbig.symm
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hcong
  have he : gap m (r + d * T) = a * (1 + B * q) := by
    have hh := Nat.sub_add_cancel hlt.le
    rw [hq] at hh
    calc
      gap m (r + d * T) = a * B * q + a := hh.symm
      _ = a * (1 + B * q) := by ring
  have hlarge : 1 + B * q ≠ 1 := by
    intro hc
    rw [hc, Nat.mul_one] at he
    omega
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hlarge
  refine ⟨T, p, hT, hp, ?_, ?_⟩
  · intro hm
    have hpB : p ∣ B := Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hm, hp⟩)
    have hpbq : p ∣ B * q := dvd_mul_of_dvd_left hpB q
    have hp1 := Nat.dvd_sub hpd hpbq
    have heq : 1 + B * q - B * q = 1 := by omega
    exact hp.ne_one (Nat.dvd_one.mp (heq ▸ hp1))
  · rw [he]
    exact dvd_mul_of_dvd_right hpd a

theorem infinitely_many_prime_divisors_in_progression {m r d : ℕ}
    (hm : 4 < m) (hd : 0 < d) :
    {p : ℕ | p.Prime ∧ ∃ k : ℕ, 0 < k ∧ p ∣ gap m (r + d * k)}.Infinite := by
  classical
  intro hf
  obtain ⟨k, p, hk, hp, hnot, hdiv⟩ := new_prime_divisor_in_progression hm hd hf.toFinset
  exact hnot (hf.mem_toFinset.mpr ⟨hp, k, hk, hdiv⟩)

/-- The nonnegative Lucas companion to the Fibonacci sequence. -/
def lucas (n : ℕ) : ℕ := 2 * Nat.fib (n + 1) - Nat.fib n

theorem lucas_lower (n : ℕ) : Nat.fib (n + 1) ≤ lucas n := by
  have h : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  unfold lucas
  omega

private theorem cast_lucas (n : ℕ) :
    (lucas n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n := by
  have h : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  unfold lucas
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

private theorem centered_gap (k n : ℕ) :
    (gap (2 * k) n : ℤ) =
      (Int.fib ((k : ℤ) - 1) - Int.fib (-(k : ℤ) - 1)) * Nat.fib (n + k) +
      (Int.fib (k : ℤ) - Int.fib (-(k : ℤ))) * Nat.fib (n + k + 1) := by
  have h₀ := Int.fib_add (k : ℤ) ((n + k : ℕ) : ℤ)
  have h₁ := Int.fib_add (-(k : ℤ)) ((n + k : ℕ) : ℤ)
  have h₂ : (k : ℤ) + ((n + k : ℕ) : ℤ) = ((2 * k + n : ℕ) : ℤ) := by push_cast; ring
  have h₃ : -(k : ℤ) + ((n + k : ℕ) : ℤ) = n := by push_cast; ring
  have h₄ : ((n + k : ℕ) : ℤ) + 1 = ((n + k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h₂, h₄] at h₀
  rw [h₃, h₄] at h₁
  rw [cast_gap]
  simp only [Int.fib_natCast] at h₀ h₁ ⊢
  rw [h₀, h₁]
  ring

theorem even_shift_factorization (k n : ℕ) :
    gap (2 * k) n = if Even k then Nat.fib k * lucas (n + k)
    else lucas k * Nat.fib (n + k) := by
  apply Int.natCast_inj.mp
  rw [centered_gap]
  have hRec := Int.fib_add_two ((k : ℤ) - 1)
  have h₁ : (k : ℤ) - 1 + 1 = k := by omega
  have h₂ : (k : ℤ) - 1 + 2 = ((k + 1 : ℕ) : ℤ) := by omega
  have h₃ : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by omega
  rw [h₁, h₂] at hRec
  simp only [Int.fib_natCast] at hRec
  rw [h₃, Int.fib_neg, Int.fib_neg]
  simp only [Int.even_coe_nat, Int.fib_natCast]
  rcases Nat.even_or_odd k with he | ho
  · have hs : ¬ Even (k + 1) := by
      rw [Nat.even_iff] at he ⊢
      omega
    rw [if_pos he, if_neg hs, if_pos he, Nat.cast_mul, cast_lucas]
    linear_combination -(Nat.fib (n + k) : ℤ) * hRec
  · have he : ¬ Even k := by
      rw [Nat.odd_iff] at ho
      rw [Nat.even_iff]
      omega
    have hs : Even (k + 1) := by
      rw [Nat.odd_iff] at ho
      rw [Nat.even_iff]
      omega
    rw [if_neg he, if_pos hs, if_neg he, Nat.cast_mul, cast_lucas]
    linear_combination -(Nat.fib (n + k) : ℤ) * hRec

theorem gap_not_prime_of_even_shift {m n : ℕ} (hm : 4 < m)
    (he : 2 ∣ m) : ¬ (gap m n).Prime := by
  obtain ⟨k, rfl⟩ := he
  have hk : 3 ≤ k := by omega
  have hf : 1 < Nat.fib k :=
    (by decide : 1 < Nat.fib 3).trans_le (Nat.fib_mono hk)
  have hl : 1 < lucas k :=
    hf.trans_le ((Nat.fib_mono (Nat.le_succ k)).trans (lucas_lower k))
  have hfn : 1 < Nat.fib (n + k) :=
    hf.trans_le (Nat.fib_mono (by omega))
  have hln : 1 < lucas (n + k) :=
    hfn.trans_le ((Nat.fib_mono (Nat.le_succ (n + k))).trans (lucas_lower _))
  rw [even_shift_factorization]
  split
  · exact Nat.not_prime_mul hf.ne' hln.ne'
  · exact Nat.not_prime_mul hl.ne' hfn.ne'

theorem fib_even_iff (n : ℕ) : 2 ∣ Nat.fib n ↔ 3 ∣ n := by
  constructor
  · intro hn
    by_contra hd
    have hc : Nat.Coprime 3 n := Nat.prime_three.coprime_iff_not_dvd.mpr hd
    have h := Nat.fib_gcd 3 n
    change (3 : ℕ).gcd n = 1 at hc
    rw [hc, Nat.fib_one, show Nat.fib 3 = 2 by decide] at h
    exact (by decide : ¬ 2 ∣ 1) (h.symm ▸ Nat.dvd_gcd dvd_rfl hn)
  · intro hn
    exact Nat.fib_dvd 3 n hn

theorem gap_not_prime_of_three_dvd_shift {m n : ℕ} (hm : 4 < m) (hn : 0 < n)
    (h₃ : 3 ∣ m) : ¬ (gap m n).Prime := by
  have he : 2 ∣ gap m n := by
    have hm : 3 ∣ m + n ↔ 3 ∣ n := (Nat.dvd_add_iff_right h₃).symm
    have he₁ := fib_even_iff (m + n)
    have he₂ := fib_even_iff n
    have hle := fib_le_shift m n
    unfold gap
    simp only [Nat.dvd_iff_mod_eq_zero] at *
    omega
  intro hp
  have h₂ := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp he
  exact (gap_lower hm hn).ne' h₂.symm

theorem necessary_shift_conditions {m n : ℕ} (hm : 4 < m) (hn : 0 < n)
    (hp : (gap m n).Prime) : ¬ 2 ∣ m ∧ ¬ 3 ∣ m :=
  ⟨fun h => gap_not_prime_of_even_shift hm h hp,
   fun h => gap_not_prime_of_three_dvd_shift hm hn h hp⟩

theorem gap_matches_integer_index {M : ℕ} (hM : 0 < M) (m : ℕ) (j : ℤ) (bound : ℕ) :
    ∃ n : ℕ, bound < n ∧ (gap m n : ZMod M) = (gapInt m j : ZMod M) := by
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨T, hp, hT⟩ := recurrence_period_int (R := ZMod M) (fun n => gapInt m n) (by
    intro n
    rw [gapInt_succ_succ, Int.cast_add])
  let D := bound + j.natAbs + 1
  let i := j + (D : ℤ) * T
  have hD : (D : ℤ) ≤ (D : ℤ) * T := by
    conv_lhs => rw [← mul_one (D : ℤ)]
    gcongr
    exact_mod_cast hp
  have hin : (bound : ℤ) < i := by
    dsimp [i]
    have hj := Int.le_natAbs (a := -j)
    rw [Int.natAbs_neg] at hj
    have hD' : (D : ℤ) = (bound : ℤ) + j.natAbs + 1 := by dsimp [D]
    omega
  have hi : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by omega)
  refine ⟨i.toNat, by omega, ?_⟩
  rw [← Int.cast_natCast, cast_gap_eq_gapInt, hi]
  exact hT.nsmul D j

theorem centered_values (k : ℕ) (hk : 0 < k) :
    gapInt (2 * (k : ℤ) + 1) (-(k : ℤ)) =
        (if Even k then Nat.fib (k + 2) else Nat.fib (k - 1)) ∧
      gapInt (2 * (k : ℤ) + 1) (-((k + 1 : ℕ) : ℤ)) =
        (if Even k then -(Nat.fib (k - 1) : ℤ) else Nat.fib (k + 2)) := by
  have h₁ : 2 * (k : ℤ) + 1 + -(k : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
  have h₂ : 2 * (k : ℤ) + 1 + -((k + 1 : ℕ) : ℤ) = k := by push_cast; ring
  have h₃ := Nat.fib_add_one hk.ne'
  have h₄ := Nat.fib_add_two (n := k)
  have hc₃ := congrArg (fun n : ℕ => (n : ℤ)) h₃
  have hc₄ := congrArg (fun n : ℕ => (n : ℤ)) h₄
  push_cast at hc₃ hc₄
  simp only [gapInt, h₁, h₂, Int.fib_neg, Int.even_coe_nat, Int.fib_natCast]
  rcases Nat.even_or_odd k with he | ho
  · have hs : ¬ Even (k + 1) := by
      rw [Nat.even_iff] at he ⊢
      omega
    simp only [he, hs, if_true, if_false]
    constructor <;> omega
  · have he : ¬ Even k := by
      rw [Nat.odd_iff] at ho
      rw [Nat.even_iff]
      omega
    have hs : Even (k + 1) := by
      rw [Nat.odd_iff] at ho
      rw [Nat.even_iff]
      omega
    simp only [he, hs, if_false, if_true]
    constructor <;> omega

theorem not_cover_if_seed_coprime {m : ℕ} (j : ℤ) (P : Finset ℕ)
    (prime : ∀ p ∈ P, p.Prime)
    (avoid : ∀ p ∈ P, ¬ (p : ℤ) ∣ gapInt m j) (bound : ℕ) :
    ∃ n : ℕ, bound < n ∧ ∀ p ∈ P, ¬ p ∣ gap m n := by
  let M := ∏ p ∈ P, p
  have hM : 0 < M := Finset.prod_pos (fun p hp => (prime p hp).pos)
  obtain ⟨n, hn, he⟩ := gap_matches_integer_index hM m j bound
  refine ⟨n, hn, fun p hp hd => ?_⟩
  have hpm : p ∣ M := Finset.dvd_prod_of_mem id hp
  have cast_zero : (gap m n : ZMod p) = 0 := by
    rw [← Nat.cast_zero, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.zero_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp hd
  let reduce : ZMod M →+* ZMod p := ZMod.castHom hpm (ZMod p)
  have hh := congrArg reduce he
  rw [map_natCast, map_intCast, cast_zero] at hh
  exact avoid p hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh.symm)

theorem cover_intersects_centered_seeds {k : ℕ} (hk : 0 < k) (P : Finset ℕ)
    (prime : ∀ p ∈ P, p.Prime)
    (covers : ∀ n : ℕ, 0 < n → ∃ p ∈ P, p ∣ gap (2 * k + 1) n) :
    (∃ p ∈ P, p ∣ Nat.fib (k - 1)) ∧ (∃ p ∈ P, p ∣ Nat.fib (k + 2)) := by
  classical
  have seed (j : ℤ) : ∃ p ∈ P, (p : ℤ) ∣ gapInt (2 * k + 1 : ℕ) j := by
    by_contra hn
    push Not at hn
    obtain ⟨n, hp, he⟩ := not_cover_if_seed_coprime j P prime hn 0
    obtain ⟨p, hpP, hpD⟩ := covers n hp
    exact he p hpP hpD
  have h := centered_values k hk
  push_cast at seed
  rcases Nat.even_or_odd k with he | ho
  · simp only [he, if_true] at h
    obtain ⟨p, hp, hd⟩ := seed (-(k : ℤ))
    obtain ⟨q, hq, hd'⟩ := seed (-((k + 1 : ℕ) : ℤ))
    rw [h.1] at hd
    rw [h.2, dvd_neg, Int.natCast_dvd_natCast] at hd'
    exact ⟨⟨q, hq, hd'⟩, ⟨p, hp, Int.natCast_dvd_natCast.mp hd⟩⟩
  · have he : ¬ Even k := by
      rw [Nat.odd_iff] at ho
      rw [Nat.even_iff]
      omega
    simp only [he, if_false] at h
    obtain ⟨p, hp, hd⟩ := seed (-(k : ℤ))
    obtain ⟨q, hq, hd'⟩ := seed (-((k + 1 : ℕ) : ℤ))
    rw [h.1, Int.natCast_dvd_natCast] at hd
    rw [h.2, Int.natCast_dvd_natCast] at hd'
    exact ⟨⟨p, hp, hd⟩, ⟨q, hq, hd'⟩⟩

theorem centered_third_value (k : ℕ) (hk : 0 < k) :
    ∃ j : ℤ, gapInt (2 * (k : ℤ) + 1) j =
      (if Even k then 2 * (Nat.fib k : ℤ) else -2 * (Nat.fib k : ℤ)) := by
  let m := 2 * (k : ℤ) + 1
  obtain ⟨h₁, h₂⟩ := centered_values k hk
  change gapInt m (-(k : ℤ)) = _ at h₁
  change gapInt m (-((k + 1 : ℕ) : ℤ)) = _ at h₂
  have h₃ := congrArg (fun n : ℕ => (n : ℤ)) (Nat.fib_add_one hk.ne')
  have h₄ := congrArg (fun n : ℕ => (n : ℤ)) (Nat.fib_add_two (n := k))
  push_cast at h₃ h₄
  by_cases he : Even k
  · have hs := gapInt_succ_succ m (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by omega,
      show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by omega] at hs
    refine ⟨-((k + 1 : ℕ) : ℤ) + 2, ?_⟩
    change gapInt m (-((k + 1 : ℕ) : ℤ) + 2) = _
    rw [if_pos he] at h₁ h₂ ⊢
    omega
  · have hs := gapInt_succ_succ m (-(k : ℤ) - 2)
    rw [show -(k : ℤ) - 2 + 2 = -(k : ℤ) by ring,
      show -(k : ℤ) - 2 + 1 = -((k + 1 : ℕ) : ℤ) by omega] at hs
    refine ⟨-(k : ℤ) - 2, ?_⟩
    change gapInt m (-(k : ℤ) - 2) = _
    rw [if_neg he] at h₁ h₂ ⊢
    omega

theorem cover_intersects_double_center {k : ℕ} (hk : 0 < k) (P : Finset ℕ)
    (prime : ∀ p ∈ P, p.Prime)
    (covers : ∀ n : ℕ, 0 < n → ∃ p ∈ P, p ∣ gap (2 * k + 1) n) :
    ∃ p ∈ P, p ∣ 2 * Nat.fib k := by
  obtain ⟨j, hj⟩ := centered_third_value k hk
  by_contra hn
  push Not at hn
  have hcast : ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by norm_cast
  have hprod : 2 * (Nat.fib k : ℤ) = ((2 * Nat.fib k : ℕ) : ℤ) := by norm_cast
  have hseed : ∀ p ∈ P, ¬ (p : ℤ) ∣ gapInt (2 * k + 1 : ℕ) j := by
    intro p hp
    rw [hcast, hj]
    by_cases he : Even k
    · rw [if_pos he, hprod, Int.natCast_dvd_natCast]
      exact hn p hp
    · rw [if_neg he, neg_mul, dvd_neg, hprod, Int.natCast_dvd_natCast]
      exact hn p hp
  obtain ⟨n, hpos, he⟩ := not_cover_if_seed_coprime j P prime hseed 0
  obtain ⟨p, hp, hd⟩ := covers n hpos
  exact he p hp hd

private theorem fib_coprime_small_gcd {u v : ℕ} (h₁ : 0 < u.gcd v)
    (h₂ : u.gcd v ≤ 2) : (Nat.fib u).Coprime (Nat.fib v) := by
  change (Nat.fib u).gcd (Nat.fib v) = 1
  rw [← Nat.fib_gcd]
  have hg : u.gcd v = 1 ∨ u.gcd v = 2 := by omega
  rcases hg with he | he <;> simp [he]

private theorem gap_cover_seed_coprimes (t : ℕ) (h₃ : ¬ 3 ∣ t) :
    (Nat.fib t).Coprime (Nat.fib (t + 3)) ∧
    (Nat.fib t).Coprime (2 * Nat.fib (t + 1)) ∧
    (Nat.fib (t + 3)).Coprime (2 * Nat.fib (t + 1)) := by
  have ht : 0 < t := by
    by_contra hn
    obtain rfl : t = 0 := by omega
    exact h₃ (dvd_zero _)
  have hc : ¬ 3 ∣ t + 3 := fun h => h₃ (Nat.dvd_sub h (dvd_refl 3))
  have ha : (Nat.fib t).Coprime 2 := by
    apply Nat.Coprime.symm
    rw [Nat.prime_two.coprime_iff_not_dvd, fib_even_iff]
    exact h₃
  have hb : (Nat.fib (t + 3)).Coprime 2 := by
    apply Nat.Coprime.symm
    rw [Nat.prime_two.coprime_iff_not_dvd, fib_even_iff]
    exact hc
  have hdt : t.gcd (t + 3) ∣ 3 := by
    have h := Nat.dvd_sub (Nat.gcd_dvd_right t (t + 3)) (Nat.gcd_dvd_left t (t + 3))
    simpa using h
  have hg : t.gcd (t + 3) = 1 :=
    (Nat.dvd_prime Nat.prime_three).mp hdt |>.resolve_right
      (fun he => h₃ (he ▸ Nat.gcd_dvd_left t (t + 3)))
  refine ⟨fib_coprime_small_gcd (by omega) (by omega), ha.mul_right ?_, hb.mul_right ?_⟩
  · apply fib_coprime_small_gcd (Nat.gcd_pos_of_pos_left _ ht)
    simp
  · apply fib_coprime_small_gcd (Nat.gcd_pos_of_pos_left _ (by omega))
    have h := Nat.dvd_sub (Nat.gcd_dvd_left (t + 3) (t + 1))
      (Nat.gcd_dvd_right (t + 3) (t + 1))
    have he : (t + 3).gcd (t + 1) ∣ 2 := by simpa using h
    exact Nat.le_of_dvd (by decide) he

theorem cover_requires_three_distinct_primes {k : ℕ} (hk : 2 ≤ k) (h₃ : ¬ 3 ∣ 2 * k + 1)
    (P : Finset ℕ) (prime : ∀ p ∈ P, p.Prime)
    (covers : ∀ n : ℕ, 0 < n → ∃ p ∈ P, p ∣ gap (2 * k + 1) n) :
    ∃ a b c : ℕ, a ∈ P ∧ b ∈ P ∧ c ∈ P ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      a ∣ Nat.fib (k - 1) ∧ b ∣ Nat.fib (k + 2) ∧ c ∣ 2 * Nat.fib k := by
  obtain ⟨⟨a, ha, had⟩, ⟨b, hb, hbd⟩⟩ :=
    cover_intersects_centered_seeds (by omega : 0 < k) P prime covers
  obtain ⟨c, hc, hcd⟩ := cover_intersects_double_center (by omega : 0 < k) P prime covers
  have ht : ¬ 3 ∣ k - 1 := by omega
  obtain ⟨hab, hac, hbc⟩ := gap_cover_seed_coprimes (k - 1) ht
  rw [show k - 1 + 3 = k + 2 by omega] at hab hbc
  rw [show k - 1 + 1 = k by omega] at hac hbc
  have distinct_of_coprime {p q u v : ℕ} (hp : p.Prime) (hu : p ∣ u) (hv : q ∣ v)
      (h : u.Coprime v) : p ≠ q := by
    rintro rfl
    have hd := Nat.dvd_gcd hu hv
    have he : u.gcd v = 1 := h
    exact hp.ne_one (Nat.dvd_one.mp (he ▸ hd))
  exact ⟨a, b, c, ha, hb, hc, distinct_of_coprime (prime a ha) had hbd hab,
    distinct_of_coprime (prime a ha) had hcd hac, distinct_of_coprime (prime b hb) hbd hcd hbc,
      had, hbd, hcd⟩

end OMA.FibonacciPrimeDifferences

#print axioms OMA.FibonacciPrimeDifferences.infinitely_many_prime_divisors_in_progression

#print axioms OMA.FibonacciPrimeDifferences.necessary_shift_conditions

#print axioms OMA.FibonacciPrimeDifferences.cover_intersects_centered_seeds

#print axioms OMA.FibonacciPrimeDifferences.cover_requires_three_distinct_primes
