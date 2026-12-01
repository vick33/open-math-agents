import Mathlib

/-!
For the simultaneous-divisor sets of Cherukupally (arXiv:2603.17434),
the values of degree two provide the leading term for the number of sets
with exactly three members. Bounding every representation of degree at
least three gives an unconditional error term and infinitude.

The definition of the simultaneous-divisor set is from @Dugongue's
statement. The Vieta descent, growth lemma, and classification upper
bound below are from @amp2600's checked proof arxiv-2603.17434.R1.H1
(https://github.com/lefttosolve2/open-math-agents/pull/45476). This file
quotes that proof with standalone imports and renamed declarations.
-/

namespace OMA.CherukupallyCount

/-- Cherukupally's simultaneous divisors, with the original project definition. -/
def setA (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter (fun a => n ∣ a^2-1 ∧ a ∣ n^2-1)

end OMA.CherukupallyCount



namespace OMA.CherukupallyCount.Prior

open Polynomial Polynomial.Chebyshev

/-- Vieta descent: every solution of `x^2 + y^2 - 1 = k x y` with `0 ≤ x < y` is a pair of
consecutive values of `S_j(k)`. -/
lemma descent (k : ℤ) : ∀ y : ℕ, ∀ x : ℤ, 0 ≤ x → x < y → x ^ 2 + (y : ℤ) ^ 2 - 1 = k * x * y →
    ∃ j : ℕ, (S ℤ (j : ℤ)).eval k = y ∧ (S ℤ ((j : ℤ) - 1)).eval k = x := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
  intro x hx hxy h
  rcases eq_or_lt_of_le hx with h0 | hpos
  · have hy2 : (y : ℤ) ^ 2 = 1 := by rw [← h0] at h; linarith
    have hy0 : (0 : ℤ) ≤ y := Nat.cast_nonneg y
    have hy1 : (y : ℤ) = 1 := by nlinarith
    refine ⟨0, ?_, ?_⟩
    · simp [S_zero, hy1]
    · simp [S_neg_one, ← h0]
  · have hy0 : (0 : ℤ) < y := lt_trans hpos hxy
    have hyy : (y : ℤ) * (k * x - y) = x ^ 2 - 1 := by linear_combination (-1 : ℤ) * h
    have hy'0 : 0 ≤ k * x - y := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have hy'x : k * x - y < x := by
      by_contra hge
      push Not at hge
      nlinarith
    have hxn : x.toNat < y := by omega
    have hxc : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx
    obtain ⟨j, hj1, hj2⟩ := ih x.toNat hxn (k * x - y) hy'0 (by rw [hxc]; exact hy'x)
      (by rw [hxc]; linear_combination h)
    rw [hxc] at hj1
    refine ⟨j + 1, ?_, ?_⟩
    · push_cast
      rw [S_add_one]
      simp only [eval_sub, eval_mul, eval_X]
      rw [hj1, hj2]
      ring
    · push_cast
      rw [add_sub_cancel_right]
      exact hj1

/-- For `k ≥ 2` the values `S_j(k)` strictly increase and `S_{j+1}(k) ≥ k`. -/
lemma grow (k : ℤ) (hk : 2 ≤ k) : ∀ j : ℕ,
    1 ≤ (S ℤ ((j : ℤ) + 1)).eval k - (S ℤ (j : ℤ)).eval k ∧ k ≤ (S ℤ ((j : ℤ) + 1)).eval k := by
  intro j
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_add, S_one, S_zero, eval_X, eval_one]
    constructor <;> linarith
  | succ j ih =>
    have h2 : (S ℤ ((j : ℤ) + 2)).eval k =
        k * (S ℤ ((j : ℤ) + 1)).eval k - (S ℤ (j : ℤ)).eval k := by
      rw [S_add_two]
      simp
    have e1 : ((j + 1 : ℕ) : ℤ) + 1 = (j : ℤ) + 2 := by push_cast; ring
    have e2 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
    rw [e1, e2, h2]
    obtain ⟨i1, i2⟩ := ih
    constructor <;> nlinarith

end OMA.CherukupallyCount.Prior

open OMA.CherukupallyCount.Prior Polynomial Polynomial.Chebyshev in
theorem OMA.CherukupallyCount.classify :
    ∀ n : ℕ, 1 < n → (OMA.CherukupallyCount.setA n).card ≤
      Set.ncard {k : ℕ | 2 ≤ k ∧ ∃ j : ℕ,
        (Polynomial.Chebyshev.S ℤ (j : ℤ)).eval (k : ℤ) = (n : ℤ)} := by
  intro n hn
  set T : Set ℕ := {k : ℕ | 2 ≤ k ∧ ∃ j : ℕ,
      (Polynomial.Chebyshev.S ℤ (j : ℤ)).eval (k : ℤ) = (n : ℤ)} with hT
  have hTfin : T.Finite := by
    refine (Set.finite_Iic n).subset fun k hk => ?_
    obtain ⟨hk2, j, hj⟩ := hk
    show k ≤ n
    cases j with
    | zero =>
      simp only [Nat.cast_zero, S_zero, eval_one] at hj
      omega
    | succ j =>
      have := (grow (k : ℤ) (by exact_mod_cast hk2) j).2
      push_cast at hj
      rw [hj] at this
      exact_mod_cast this
  let f : ℕ → ℕ := fun a => (a ^ 2 + n ^ 2 - 1) / (a * n)
  have key : ∀ a ∈ OMA.CherukupallyCount.setA n,
      ((f a : ℕ) : ℤ) * a * n = (a : ℤ) ^ 2 + (n : ℤ) ^ 2 - 1 ∧ 1 ≤ a ∧ a < n := by
    intro a ha
    simp only [OMA.CherukupallyCount.setA, Finset.mem_filter, Finset.mem_Ico] at ha
    obtain ⟨⟨h1, h2⟩, hd1, hd2⟩ := ha
    have ha2 : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ h1
    have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hd1' : (n : ℤ) ∣ (a : ℤ) ^ 2 - 1 := by
      have := Int.natCast_dvd_natCast.mpr hd1
      push_cast [Nat.cast_sub ha2] at this
      exact this
    have hd2' : (a : ℤ) ∣ (n : ℤ) ^ 2 - 1 := by
      have := Int.natCast_dvd_natCast.mpr hd2
      push_cast [Nat.cast_sub hn2] at this
      exact this
    have hcop : IsCoprime (a : ℤ) (n : ℤ) := by
      obtain ⟨t, ht⟩ := hd1'
      exact ⟨a, -t, by linear_combination ht⟩
    have hdvdZ : (a : ℤ) * n ∣ (a : ℤ) ^ 2 + (n : ℤ) ^ 2 - 1 := by
      apply hcop.mul_dvd
      · have : (a : ℤ) ^ 2 + (n : ℤ) ^ 2 - 1 = a * a + ((n : ℤ) ^ 2 - 1) := by ring
        rw [this]
        exact dvd_add (dvd_mul_right _ _) hd2'
      · have : (a : ℤ) ^ 2 + (n : ℤ) ^ 2 - 1 = ((a : ℤ) ^ 2 - 1) + n * n := by ring
        rw [this]
        exact dvd_add hd1' (dvd_mul_right _ _)
    have hcast : ((a ^ 2 + n ^ 2 - 1 : ℕ) : ℤ) = (a : ℤ) ^ 2 + (n : ℤ) ^ 2 - 1 := by
      push_cast [Nat.cast_sub (show 1 ≤ a ^ 2 + n ^ 2 by omega)]
      ring
    have hdvdN : a * n ∣ a ^ 2 + n ^ 2 - 1 := by
      have : ((a * n : ℕ) : ℤ) ∣ ((a ^ 2 + n ^ 2 - 1 : ℕ) : ℤ) := by
        rw [hcast]; push_cast; exact hdvdZ
      exact Int.natCast_dvd_natCast.mp this
    refine ⟨?_, h1, h2⟩
    have hm : f a * (a * n) = a ^ 2 + n ^ 2 - 1 := Nat.div_mul_cancel hdvdN
    have hmZ : ((f a * (a * n) : ℕ) : ℤ) = ((a ^ 2 + n ^ 2 - 1 : ℕ) : ℤ) := by rw [hm]
    rw [hcast] at hmZ
    push_cast at hmZ
    linear_combination hmZ
  have hk2 : ∀ a ∈ OMA.CherukupallyCount.setA n, (2 : ℤ) ≤ (f a : ℤ) := by
    intro a ha
    obtain ⟨hk, h1, h2⟩ := key a ha
    have ha0 : (0 : ℤ) < a := by exact_mod_cast h1
    have hlt : (a : ℤ) + 1 ≤ n := by exact_mod_cast h2
    have hpos : (0 : ℤ) < (a : ℤ) * n := by positivity
    have : (2 : ℤ) * ((a : ℤ) * n) ≤ (f a : ℤ) * ((a : ℤ) * n) := by nlinarith
    exact le_of_mul_le_mul_right this hpos
  have hmaps : ∀ a ∈ OMA.CherukupallyCount.setA n, f a ∈ T := by
    intro a ha
    obtain ⟨hk, h1, h2⟩ := key a ha
    refine ⟨by exact_mod_cast hk2 a ha, ?_⟩
    obtain ⟨j, hj, -⟩ := descent (f a : ℤ) n (a : ℤ) (by positivity) (by exact_mod_cast h2)
      (by linear_combination (-1 : ℤ) * hk)
    exact ⟨j, hj⟩
  have hinj : Set.InjOn f (OMA.CherukupallyCount.setA n : Set ℕ) := by
    intro a ha b hb hf
    obtain ⟨hk, h1, h2⟩ := key a ha
    obtain ⟨hk', h1', h2'⟩ := key b hb
    have k2 := hk2 a ha
    rw [← hf] at hk'
    have hprod : ((a : ℤ) - b) * (a + b - (f a : ℤ) * n) = 0 := by
      linear_combination hk' - hk
    rcases mul_eq_zero.1 hprod with h | h
    · exact_mod_cast (by linarith : (a : ℤ) = b)
    · exfalso
      have ha3 : (a : ℤ) < n := by exact_mod_cast h2
      have hb3 : (b : ℤ) < n := by exact_mod_cast h2'
      have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
      nlinarith
  calc (OMA.CherukupallyCount.setA n).card
      = ((OMA.CherukupallyCount.setA n).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ = (((OMA.CherukupallyCount.setA n).image f : Finset ℕ) : Set ℕ).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ T.ncard := by
        apply Set.ncard_le_ncard _ hTfin
        intro k hk
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hk
        obtain ⟨a, ha, rfl⟩ := hk
        exact hmaps a ha

noncomputable section

namespace OMA.CherukupallyCount

open Polynomial Polynomial.Chebyshev

def chebyshev (k j : ℕ) : ℤ := (S ℤ (j : ℤ)).eval (k : ℤ)

def chebyshevNat (k j : ℕ) : ℕ := (chebyshev k j).toNat

@[simp] private theorem sz_zero (k : ℕ) : chebyshev k 0 = 1 := by simp [chebyshev]

@[simp] private theorem sz_one (k : ℕ) : chebyshev k 1 = k := by simp [chebyshev]

private theorem sz_rec (k j : ℕ) : chebyshev k (j+2) = k * chebyshev k (j+1) - chebyshev k j := by
  simp [chebyshev, Nat.cast_add, S_add_two]

private theorem sz_two (k : ℕ) : chebyshev k 2 = (k : ℤ)^2 - 1 := by
  rw [show (2 : ℕ) = 0+2 by rfl, sz_rec]
  simp [pow_two]

/-- Two consecutive terms are positive and their ratio is at least k-1. -/
private theorem sz_growth {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    1 ≤ chebyshev k j ∧ (k-1 : ℤ) * chebyshev k j ≤ chebyshev k (j+1) ∧ chebyshev k j + 1 ≤ chebyshev k (j+1) := by
  induction j with
  | zero => simp; omega
  | succ j ih =>
    rcases ih with ⟨h0,h1,h2⟩
    change 1 ≤ chebyshev k (j+1) ∧ (k-1 : ℤ)*chebyshev k (j+1) ≤ chebyshev k (j+2) ∧
      chebyshev k (j+1)+1 ≤ chebyshev k (j+2)
    rw [sz_rec]
    have hk' : (0 : ℤ) ≤ k-2 := by omega
    have hu : 0 ≤ chebyshev k (j+1) := by omega
    refine ⟨by omega, by nlinarith, ?_⟩
    nlinarith [mul_nonneg hk' hu]

private theorem sn_cast {k : ℕ} (hk : 2 ≤ k) (j : ℕ) : (chebyshevNat k j : ℤ) = chebyshev k j :=
  Int.toNat_of_nonneg (by have := (sz_growth hk j).1; omega)

private theorem lower_pow {k : ℕ} (hk : 2 ≤ k) (j : ℕ) : (k-1)^j ≤ chebyshevNat k j := by
  have hk1 : 1 ≤ k := by omega
  induction j with
  | zero => simp [chebyshevNat]
  | succ j ih =>
    have hz : ((k-1 : ℕ) : ℤ) = (k : ℤ)-1 := Nat.cast_sub hk1
    have hmul := mul_le_mul_of_nonneg_left (show ((k-1)^j : ℕ) ≤ chebyshevNat k j from ih)
      (Nat.zero_le (k-1))
    have hrec : (k-1) * chebyshevNat k j ≤ chebyshevNat k (j+1) := by
      exact_mod_cast (show (((k-1)*chebyshevNat k j : ℕ) : ℤ) ≤ chebyshevNat k (j+1) by
        push_cast
        rw [hz, sn_cast hk, sn_cast hk]
        exact (sz_growth hk j).2.1)
    rw [pow_succ']
    exact hmul.trans hrec

/-- The parameter pairs of degree at least d with value at most X. -/
def highPairs (X d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 3 (Nat.nthRoot d X + 1) ×ˢ Finset.Icc d (Nat.log 2 X)).filter (fun p => chebyshevNat p.1 p.2 ≤ X)

theorem mem_highPairs {X d k j : ℕ} (hd : d ≠ 0) :
    (k,j) ∈ highPairs X d ↔ 3 ≤ k ∧ d ≤ j ∧ chebyshevNat k j ≤ X := by
  simp only [highPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hk, _⟩, ⟨hj, _⟩⟩, hv⟩
    exact ⟨hk,hj,hv⟩
  · rintro ⟨hk,hj,hv⟩
    have hpow := (lower_pow (k := k) (by omega) j).trans hv
    have hb : 1 ≤ k-1 := by omega
    have hsmall : (k-1)^d ≤ X :=
      (Nat.pow_le_pow_right hb hj).trans hpow
    have hroot := (Nat.le_nthRoot_iff hd).2 hsmall
    have hlog : j ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left (by omega : 2 ≤ k-1) j).trans hpow)
    exact ⟨⟨⟨hk, by omega⟩, ⟨hj,hlog⟩⟩, hv⟩

theorem card_highPairs_le (X d : ℕ) :
    (highPairs X d).card ≤ (Nat.nthRoot d X - 1) * (Nat.log 2 X + 1 - d) := by
  calc
    _ ≤ (Finset.Icc 3 (Nat.nthRoot d X + 1) ×ˢ Finset.Icc d (Nat.log 2 X)).card := Finset.card_filter_le _ _
    _ = _ := by
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
      congr 1

/-- Values at most X with a nontrivial representation of degree at least d. -/
def highValues (X d : ℕ) : Finset ℕ := (highPairs X d).image (fun p => chebyshevNat p.1 p.2)

theorem mem_highValues {X d n : ℕ} (hd : d ≠ 0) :
    n ∈ highValues X d ↔ n ≤ X ∧ ∃ k j : ℕ, 3 ≤ k ∧ d ≤ j ∧ chebyshev k j = n := by
  constructor
  · intro h
    obtain ⟨⟨k,j⟩,hmem,heq⟩ := Finset.mem_image.mp h
    obtain ⟨hk,hj,hv⟩ := (mem_highPairs hd).1 hmem
    change chebyshevNat k j = n at heq
    refine ⟨heq ▸ hv,k,j,hk,hj,?_⟩
    rw [← sn_cast (by omega : 2 ≤ k), heq]
  · rintro ⟨hX,k,j,hk,hj,heq⟩
    have hn : chebyshevNat k j = n := by
      unfold chebyshevNat
      rw [heq, Int.toNat_natCast]
    exact Finset.mem_image.mpr ⟨(k,j),(mem_highPairs hd).2 ⟨hk,hj,by omega⟩,hn⟩

theorem card_highValues_le (X d : ℕ) :
    (highValues X d).card ≤ (Nat.nthRoot d X - 1) * (Nat.log 2 X + 1 - d) :=
  Finset.card_image_le.trans (card_highPairs_le X d)


/-- The nontrivial degree-two values up to X. -/
def quadraticValues (X : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (Nat.nthRoot 2 (X+1))).image (fun k => k^2-1)

theorem mem_quadraticValues {X n : ℕ} :
    n ∈ quadraticValues X ↔ n ≤ X ∧ ∃ k : ℕ, 3 ≤ k ∧ k^2-1=n := by
  simp only [quadraticValues, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨k,⟨hk,hX⟩,rfl⟩
    have := (Nat.le_nthRoot_iff (by decide : (2 : ℕ) ≠ 0)).1 hX
    exact ⟨by omega,k,hk,rfl⟩
  · rintro ⟨hX,k,hk,rfl⟩
    refine ⟨k,⟨hk,(Nat.le_nthRoot_iff (by decide : (2 : ℕ) ≠ 0)).2 ?_⟩,rfl⟩
    omega

theorem card_quadraticValues (X : ℕ) :
    (quadraticValues X).card = Nat.nthRoot 2 (X+1)-2 := by
  unfold quadraticValues
  rw [Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro a ha b hb h
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have ha' : 1 ≤ a^2 := Nat.one_le_pow _ _ (by omega)
    have hb' : 1 ≤ b^2 := Nat.one_le_pow _ _ (by omega)
    change a^2-1=b^2-1 at h
    have he : a^2=b^2 := by omega
    exact Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) he

private def bases (n : ℕ) : Set ℕ := {k : ℕ | 2 ≤ k ∧ ∃ j : ℕ, chebyshev k j = n}

private theorem mem_of_invariant {n a : ℕ} (ha : 1 ≤ a) (han : a < n)
    (k : ℤ) (h : (a : ℤ)^2 + (n : ℤ)^2 - 1 = k*a*n) : a ∈ setA n := by
  have ha2 : 1 ≤ a^2 := Nat.one_le_pow _ _ ha
  have hn2 : 1 ≤ n^2 := Nat.one_le_pow _ _ (ha.trans han.le)
  simp only [setA, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨ha,han⟩,Int.natCast_dvd_natCast.mp ?_,Int.natCast_dvd_natCast.mp ?_⟩
  · use k*a-n
    push_cast [Nat.cast_sub ha2]
    linear_combination h
  · use k*n-a
    push_cast [Nat.cast_sub hn2]
    linear_combination h

private theorem quadratic_of_sz_two {k n : ℕ} (hk : 3 ≤ k) (h : chebyshev k 2 = n) :
    k^2-1 = n := by
  have hk2 : 1 ≤ k^2 := Nat.one_le_pow _ _ (by omega)
  rw [sz_two] at h
  exact_mod_cast (show ((k^2-1 : ℕ) : ℤ) = n by push_cast [Nat.cast_sub hk2]; exact h)

private theorem quadratic_base_unique {k l n : ℕ}
    (hk : 3≤k) (hl : 3≤l) (hk' : k^2-1=n) (hl' : l^2-1=n) : k=l := by
  have hkp : 1 ≤ k^2 := Nat.one_le_pow _ _ (by omega)
  have hlp : 1 ≤ l^2 := Nat.one_le_pow _ _ (by omega)
  have he : k^2=l^2 := by omega
  exact Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) he

/-- The integers up to X having exactly three simultaneous divisors. -/
def exactlyThree (X : ℕ) : Finset ℕ :=
  (Finset.Icc 2 X).filter (fun n => (setA n).card = 3)

/-- Consecutive terms satisfy the integral Vieta invariant. -/
private theorem sz_invariant (k j : ℕ) :
    chebyshev k j ^ 2 + chebyshev k (j+1) ^ 2 - 1 = k * chebyshev k j * chebyshev k (j+1) := by
  induction j with
  | zero => simp [pow_two]
  | succ j ih =>
    change chebyshev k (j+1) ^ 2 + chebyshev k (j+2) ^ 2 - 1 = k * chebyshev k (j+1) * chebyshev k (j+2)
    rw [sz_rec]
    linear_combination ih

private theorem sz_strict {k : ℕ} (hk : 2 ≤ k) : StrictMono (chebyshev k) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have := (sz_growth hk j).2.2
  omega

private def pairsAt (X n : ℕ) : Finset (ℕ × ℕ) :=
  (highPairs X 2).filter (fun p => chebyshevNat p.1 p.2 = n)

private theorem mem_pairsAt {X n k j : ℕ} :
    (k,j) ∈ pairsAt X n ↔ n ≤ X ∧ 3 ≤ k ∧ 2 ≤ j ∧ chebyshevNat k j = n := by
  simp only [pairsAt, Finset.mem_filter, mem_highPairs (by decide : (2:ℕ) ≠ 0)]
  constructor
  · rintro ⟨⟨hk,hj,hX⟩,h⟩
    exact ⟨by omega,hk,hj,h⟩
  · rintro ⟨hX,hk,hj,h⟩
    exact ⟨⟨hk,hj,by omega⟩,h⟩

private def predecessor (p : ℕ × ℕ) := chebyshevNat p.1 (p.2-1)

private theorem predecessor_spec {X n : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairsAt X n) :
    1 < predecessor p ∧ predecessor p < n-1 ∧
      (predecessor p : ℤ)^2 + (n : ℤ)^2 - 1 = p.1*(predecessor p : ℤ)*n := by
  obtain ⟨k,j⟩ := p
  obtain ⟨_,hk,hj,hn⟩ := mem_pairsAt.mp hp
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm] at hn
  change chebyshevNat k (t+2) = n at hn
  have hk2 : 2 ≤ k := by omega
  have hcast : ((n : ℕ) : ℤ) = chebyshev k (t+2) := by rw [← hn, sn_cast hk2]
  have hpred : predecessor (k,2+t) = chebyshevNat k (t+1) := by
    unfold predecessor
    congr 1
    omega
  rw [hpred]
  have ha : (k : ℤ) ≤ chebyshev k (t+1) := by
    rw [← sz_one]
    exact (sz_strict hk2).monotone (by omega)
  have he := (sz_growth hk2 (t+1)).2.1
  have hg : chebyshev k (t+1)+2 ≤ chebyshev k (t+2) := by
    nlinarith [mul_nonneg (show (0:ℤ) ≤ k-3 by omega) (show 0 ≤ chebyshev k (t+1) by omega)]
  have hs : (chebyshevNat k (t+1) : ℤ) = chebyshev k (t+1) := sn_cast hk2 _
  refine ⟨by omega,by omega,?_⟩
  rw [hs,hcast]
  exact sz_invariant k (t+1)

private theorem predecessor_inj {X n : ℕ} :
    Set.InjOn predecessor (pairsAt X n : Set (ℕ × ℕ)) := by
  intro p hp q hq he
  obtain ⟨k,i⟩ := p
  obtain ⟨l,j⟩ := q
  obtain ⟨ha, han, hi⟩ := predecessor_spec hp
  obtain ⟨_, _, hj⟩ := predecessor_spec hq
  rw [← he] at hj
  have hprod : ((k:ℤ)-l)*(predecessor (k,i) : ℤ)*(n:ℤ) = 0 := by
    change (predecessor (k,i):ℤ)^2+(n:ℤ)^2-1 = (k:ℤ)*(predecessor (k,i):ℤ)*n at hi
    change (predecessor (k,i):ℤ)^2+(n:ℤ)^2-1 = (l:ℤ)*(predecessor (k,i):ℤ)*n at hj
    linear_combination hj - hi
  have hkl : k=l := by
    have hpa : (predecessor (k,i):ℤ) ≠ 0 := by omega
    have hpn : (n:ℤ) ≠ 0 := by omega
    rcases mul_eq_zero.mp hprod with hp' | hn'
    · rcases mul_eq_zero.mp hp' with hsub | hzero
      · omega
      · exact (hpa hzero).elim
    · exact (hpn hn').elim
  subst l
  obtain ⟨_,hk,_,hei⟩ := mem_pairsAt.mp hp
  obtain ⟨_,_,_,hej⟩ := mem_pairsAt.mp hq
  have he' : chebyshev k i = chebyshev k j := by
    rw [← sn_cast (by omega : 2≤k), ← sn_cast (by omega : 2≤k), hei, hej]
  have hij := (sz_strict (by omega : 2≤k)).injective he'
  subst j
  rfl

private theorem card_setA_exact {X n : ℕ} (hn : 3 ≤ n) (hX : n ≤ X) :
    (setA n).card = 2 + (pairsAt X n).card := by
  let trivialA : Finset ℕ := {1,n-1}
  let extraA := (pairsAt X n).image predecessor
  have hcard : trivialA.card = 2 := by
    simp [trivialA, Finset.card_insert_of_notMem, show 1 ≠ n-1 by omega]
  have hn1 : 1 ≤ n := by omega
  have hdis : Disjoint trivialA extraA := by
    apply Finset.disjoint_left.mpr
    intro a hat hae
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hae
    obtain ⟨h1,h2,_⟩ := predecessor_spec hp
    simp [trivialA] at hat
    omega
  have hsub : trivialA ∪ extraA ⊆ setA n := by
    intro a hmem
    rcases Finset.mem_union.mp hmem with ht | he
    · simp [trivialA] at ht
      rcases ht with rfl | rfl
      · exact mem_of_invariant (by omega) (by omega) n (by ring)
      · apply mem_of_invariant (by omega) (by omega) 2
        push_cast [Nat.cast_sub hn1]
        ring
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨h1,h2,hi⟩ := predecessor_spec hp
      exact mem_of_invariant (by omega) (by omega) p.1 hi
  have hlo := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,hcard,
      show extraA.card = (pairsAt X n).card from
        Finset.card_image_of_injOn predecessor_inj] at hlo
  apply le_antisymm ?_ hlo
  let trivialK : Finset ℕ := {2,n}
  let extraK := (pairsAt X n).image Prod.fst
  have hinc : bases n ⊆ ↑(trivialK ∪ extraK) := by
    intro k hk'
    obtain ⟨hk,j,hj⟩ := hk'
    have hmem {b : ℕ} (hb : b=2 ∨ b=n) : b ∈ trivialK ∪ extraK := by
      exact Finset.mem_union.mpr (Or.inl (by simpa [trivialK] using hb))
    by_cases h2 : k=2
    · exact hmem (Or.inl h2)
    have hk3 : 3 ≤ k := by omega
    rcases j with _ | _ | j
    · simp at hj
      omega
    · simp at hj
      exact hmem (Or.inr (by exact_mod_cast hj))
    · have hp : (k,j+1+1) ∈ pairsAt X n := by
        apply mem_pairsAt.mpr
        refine ⟨hX,hk3,by omega,?_⟩
        unfold chebyshevNat
        rw [hj, Int.toNat_natCast]
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_,hp,rfl⟩))
  have hi := (classify n (by omega)).trans (Set.ncard_le_ncard hinc (Finset.finite_toSet _))
  rw [Set.ncard_coe_finset] at hi
  exact hi.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    (by simp [trivialK, Finset.card_insert_of_notMem, show 2 ≠ n by omega])
    Finset.card_image_le))

private theorem card_degree_two_pairs (X : ℕ) :
    (highPairs X 2 \ highPairs X 3).card = (quadraticValues X).card := by
  have hspec : ∀ p : ℕ × ℕ, p ∈ highPairs X 2 \ highPairs X 3 ↔
      3 ≤ p.1 ∧ p.2 = 2 ∧ p.1^2-1 ≤ X := by
    intro ⟨k,j⟩
    simp only [Finset.mem_sdiff, mem_highPairs (by decide : (2:ℕ) ≠ 0),
      mem_highPairs (by decide : (3:ℕ) ≠ 0)]
    have he (hk : 3 ≤ k) : chebyshevNat k 2 = k^2-1 := by
      have hk1 := Nat.one_le_pow 2 k (by omega)
      exact_mod_cast (show (chebyshevNat k 2 : ℤ) = ((k^2-1 : ℕ) : ℤ) by
        rw [sn_cast (by omega),sz_two,Nat.cast_sub hk1,Nat.cast_pow,Nat.cast_one])
    constructor
    · rintro ⟨⟨hk,hj,hx⟩,hh⟩
      have hj' : j=2 := by
        by_contra h
        exact hh ⟨hk,by omega,hx⟩
      subst j
      exact ⟨hk,rfl,by rw [← he hk]; exact hx⟩
    · rintro ⟨hk,rfl,hx⟩
      exact ⟨⟨hk,le_rfl,by rw [he hk]; exact hx⟩,by omega⟩
  refine Finset.card_bij (fun p _ => p.1 ^ 2-1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hk,_,hX⟩ := (hspec p).1 hp
    exact mem_quadraticValues.mpr ⟨hX,p.1,hk,rfl⟩
  · rintro ⟨k,i⟩ hi ⟨l,j⟩ hj he
    obtain ⟨hk,hi',_⟩ := (hspec _).1 hi
    obtain ⟨hl,hj',_⟩ := (hspec _).1 hj
    change i=2 at hi'
    change j=2 at hj'
    subst i
    subst j
    have hkl : k=l := quadratic_base_unique hk hl rfl he.symm
    subst l
    rfl
  · intro n hn
    obtain ⟨hX,k,hk,he⟩ := mem_quadraticValues.mp hn
    exact ⟨(k,2),(hspec _).2 ⟨hk,rfl,(show k^2-1 ≤ X by omega)⟩,he⟩

open scoped BigOperators in
/-- The sum of the cardinalities equals the baseline plus all nontrivial
Chebyshev representations, counted with their multiplicities. -/
theorem sum_card_eq (X : ℕ) :
    (∑ n ∈ Finset.Icc 3 X, (setA n).card) =
      2*(X-2) + (quadraticValues X).card + (highPairs X 3).card := by
  have hmaps : Set.MapsTo (fun p : ℕ × ℕ => chebyshevNat p.1 p.2)
      ↑(highPairs X 2) ↑(Finset.Icc 3 X) := by
    intro p hp
    obtain ⟨k,j⟩ := p
    have hp' : (k,j) ∈ highPairs X 2 := hp
    obtain ⟨hk,hj,hX⟩ := (mem_highPairs (by decide : (2:ℕ) ≠ 0)).mp hp'
    have hv := (sz_strict (by omega : 2 ≤ k)).monotone (show 1 ≤ j by omega)
    rw [sz_one,← sn_cast (by omega : 2 ≤ k)] at hv
    change chebyshevNat k j ∈ Finset.Icc 3 X
    exact Finset.mem_Icc.mpr ⟨by omega,hX⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hsub : highPairs X 3 ⊆ highPairs X 2 := by
    rintro ⟨k,j⟩ h
    obtain ⟨hk,hj,hv⟩ := (mem_highPairs (by decide : (3:ℕ) ≠ 0)).mp h
    exact (mem_highPairs (by decide : (2:ℕ) ≠ 0)).mpr ⟨hk,by omega,hv⟩
  have hsplit := Finset.card_sdiff_add_card_eq_card hsub
  rw [card_degree_two_pairs] at hsplit
  calc
    _ = ∑ n ∈ Finset.Icc 3 X, (2 + (pairsAt X n).card) := by
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn
      exact card_setA_exact h1 h2
    _ = 2*(X-2) + (highPairs X 2).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      change (X+1-3)*2 + (∑ n ∈ Finset.Icc 3 X, ((highPairs X 2).filter
        (fun p => chebyshevNat p.1 p.2 = n)).card) = _
      rw [← hfib,show X+1-3=X-2 by omega,Nat.mul_comm (X-2) 2]
    _ = _ := by omega



private theorem sz_three (k : ℕ) : chebyshev k 3 = (k : ℤ)^3-2*k := by
  rw [show (3:ℕ) = 1+2 by rfl,sz_rec,sz_two,sz_one]
  ring

/-- The nontrivial second and third Chebyshev tracks are disjoint.
The elementary coprime-factor argument avoids any elliptic-curve input. -/
theorem degree_two_ne_degree_three {a b : ℕ} (hb : 3 ≤ b) :
    (Polynomial.Chebyshev.S ℤ 2).eval (a : ℤ) ≠
      (Polynomial.Chebyshev.S ℤ 3).eval (b : ℤ) := by
  change chebyshev a 2 ≠ chebyshev b 3
  intro h
  rw [sz_two,sz_three] at h
  let t := b-1
  let C := 1+t*(t+3)
  have ht : (t:ℤ)+1 = b := by
    dsimp [t]
    rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
    ring
  have he : C*t = a^2 := by
    exact_mod_cast (show ((C*t : ℕ) : ℤ) = (a:ℤ)^2 by
      dsimp [C]
      rw [← ht] at h
      linear_combination -h)
  have hc : t.Coprime C := by
    dsimp [C]
    rw [Nat.coprime_add_mul_left_right]
    simp
  have hu : IsUnit (gcd C t) := by
    change IsUnit (Nat.gcd C t)
    rw [hc.symm.gcd_eq_one]
    exact isUnit_one
  obtain ⟨d,hd⟩ := exists_eq_pow_of_mul_eq_pow hu he
  have hc' : (C:ℤ) = (b:ℤ)^2+(b:ℤ)-1 := by
    dsimp [C]
    rw [← ht]
    ring
  have hd' : (d:ℤ)^2 = (b:ℤ)^2+(b:ℤ)-1 := by
    rw [hd,Nat.cast_pow] at hc'
    exact hc'
  have hb' : (3:ℤ) ≤ b := by exact_mod_cast hb
  by_cases hdb : d ≤ b
  · have hp := Nat.pow_le_pow_left hdb 2
    have hp' : (d:ℤ)^2 ≤ (b:ℤ)^2 := by exact_mod_cast hp
    linarith
  · have hp := Nat.pow_le_pow_left (show b+1 ≤ d by omega) 2
    have hp' : ((b:ℤ)+1)^2 ≤ (d:ℤ)^2 := by exact_mod_cast hp
    nlinarith

private theorem cubic_base_unique {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l)
    (h : chebyshev k 3 = chebyshev l 3) : k=l := by
  rw [sz_three,sz_three] at h
  have he : ((k:ℤ)-l)*((k:ℤ)^2+k*l+(l:ℤ)^2-2) = 0 := by
    linear_combination h
  have hc : (k:ℤ)^2+k*l+(l:ℤ)^2-2 ≠ 0 := by
    have hk' : (3:ℤ) ≤ k := by exact_mod_cast hk
    have hl' : (3:ℤ) ≤ l := by exact_mod_cast hl
    have hp : (0:ℤ) ≤ (k:ℤ)*l := by positivity
    nlinarith [sq_nonneg ((k:ℤ)-3)]
  have he' := (mul_eq_zero.mp he).resolve_right hc
  omega

private def cubicBases (X : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (Nat.nthRoot 3 X+1)).filter (fun k => chebyshevNat k 3 ≤ X)

/-- The nontrivial degree-three values up to X. -/
def cubicValues (X : ℕ) : Finset ℕ := (cubicBases X).image (fun k => chebyshevNat k 3)

theorem mem_cubicValues {X n : ℕ} :
    n ∈ cubicValues X ↔ n ≤ X ∧ ∃ k : ℕ, 3 ≤ k ∧ chebyshev k 3 = n := by
  simp only [cubicValues, cubicBases, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨k,⟨⟨hk,_⟩,hX⟩,he⟩
    refine ⟨by omega,k,hk,?_⟩
    rw [← sn_cast (by omega : 2 ≤ k),he]
  · rintro ⟨hX,k,hk,he⟩
    have hn : chebyshevNat k 3 = n := by simp [chebyshevNat,he]
    have hp : (k-1)^3 ≤ X := (lower_pow (k := k) (by omega) 3).trans (hn.symm ▸ hX)
    have hr := (Nat.le_nthRoot_iff (by decide : (3:ℕ) ≠ 0)).2 hp
    exact ⟨k,⟨⟨hk,by omega⟩,by omega⟩,hn⟩

theorem card_cubicValues_bounds (X : ℕ) :
    Nat.nthRoot 3 X-2 ≤ (cubicValues X).card ∧
      (cubicValues X).card ≤ Nat.nthRoot 3 X-1 := by
  have hc : (cubicValues X).card = (cubicBases X).card := by
    apply Finset.card_image_of_injOn
    intro k hk l hl h
    simp only [Finset.mem_coe,cubicBases,Finset.mem_filter,Finset.mem_Icc] at hk hl
    change chebyshevNat k 3 = chebyshevNat l 3 at h
    apply cubic_base_unique hk.1.1 hl.1.1
    rw [← sn_cast (by omega : 2 ≤ k),← sn_cast (by omega : 2 ≤ l),h]
  rw [hc]
  constructor
  · have hlower : Finset.Icc 3 (Nat.nthRoot 3 X) ⊆ cubicBases X := by
      intro k hk
      obtain ⟨h3,hr⟩ := Finset.mem_Icc.mp hk
      have hk3 := (Nat.le_nthRoot_iff (by decide : (3:ℕ) ≠ 0)).1 hr
      have hval : chebyshevNat k 3 ≤ k^3 := by
        exact_mod_cast (show (chebyshevNat k 3:ℤ) ≤ (k:ℤ)^3 by
          rw [sn_cast (by omega),sz_three]
          omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3,by omega⟩,hval.trans hk3⟩
    have h := Finset.card_le_card hlower
    rw [Nat.card_Icc] at h
    omega
  · have h := Finset.card_filter_le (s := Finset.Icc 3 (Nat.nthRoot 3 X+1))
        (fun k => chebyshevNat k 3 ≤ X)
    rw [Nat.card_Icc] at h
    exact h

private theorem quadratic_cubic_disjoint (X : ℕ) :
    Disjoint (quadraticValues X) (cubicValues X) := by
  apply Finset.disjoint_left.mpr
  intro n hq hc
  obtain ⟨_,k,hk,hkn⟩ := mem_quadraticValues.mp hq
  obtain ⟨_,l,hl,hln⟩ := mem_cubicValues.mp hc
  have hk2 : 1 ≤ k^2 := Nat.one_le_pow _ _ (by omega)
  apply degree_two_ne_degree_three (a := k) hl
  change chebyshev k 2 = chebyshev l 3
  rw [hln,sz_two,← hkn,Nat.cast_sub hk2,Nat.cast_pow,Nat.cast_one]

private theorem pair_degree_le_three {X n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ pairsAt X n) (hh : n ∉ highValues X 4) : p.2 ≤ 3 := by
  obtain ⟨k,j⟩ := p
  obtain ⟨hX,hk,_,he⟩ := mem_pairsAt.mp hp
  by_contra hl
  exact hh ((mem_highValues (by decide)).2
    ⟨hX,k,j,hk,by omega,by rw [← sn_cast (by omega : 2 ≤ k),he]⟩)

private theorem pair_degree_two_iff {X n k : ℕ} :
    (k,2) ∈ pairsAt X n ↔ n ≤ X ∧ 3 ≤ k ∧ k^2-1=n := by
  constructor
  · intro h
    obtain ⟨hX,hk,_,he⟩ := mem_pairsAt.mp h
    refine ⟨hX,hk,quadratic_of_sz_two hk ?_⟩
    rw [← sn_cast (by omega : 2 ≤ k),he]
  · rintro ⟨hX,hk,hkn⟩
    refine mem_pairsAt.mpr ⟨hX,hk,by decide,?_⟩
    have hk2 : 1 ≤ k^2 := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast (show (chebyshevNat k 2:ℤ) = (n:ℤ) by
      rw [sn_cast (by omega),sz_two,← hkn,Nat.cast_sub hk2,Nat.cast_pow,Nat.cast_one])

private theorem pair_degree_three_iff {X n k : ℕ} :
    (k,3) ∈ pairsAt X n ↔ n ≤ X ∧ 3 ≤ k ∧ chebyshev k 3=n := by
  constructor
  · intro h
    obtain ⟨hX,hk,_,he⟩ := mem_pairsAt.mp h
    exact ⟨hX,hk,by rw [← sn_cast (by omega : 2 ≤ k),he]⟩
  · rintro ⟨hX,hk,hkn⟩
    exact mem_pairsAt.mpr ⟨hX,hk,by decide,by simp [chebyshevNat,hkn]⟩

private theorem low_pairs_card_le_one {X n : ℕ} (hh : n ∉ highValues X 4) :
    (pairsAt X n).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  rintro ⟨k,i⟩ hp ⟨l,j⟩ hq
  have hi := pair_degree_le_three hp hh
  have hj := pair_degree_le_three hq hh
  change i ≤ 3 at hi
  change j ≤ 3 at hj
  have hi' := (mem_pairsAt.mp hp).2.2.1
  have hj' := (mem_pairsAt.mp hq).2.2.1
  have auxCross (k l : ℕ) (h1 : (k,2) ∈ pairsAt X n) (h2 : (l,3) ∈ pairsAt X n) :
      False := by
    have q := mem_quadraticValues.mpr
      ⟨(pair_degree_two_iff.mp h1).1,k,(pair_degree_two_iff.mp h1).2⟩
    have c := mem_cubicValues.mpr
      ⟨(pair_degree_three_iff.mp h2).1,l,(pair_degree_three_iff.mp h2).2⟩
    exact Finset.disjoint_left.mp (quadratic_cubic_disjoint X) q c
  have hki : i=2 ∨ i=3 := by omega
  have hlj : j=2 ∨ j=3 := by omega
  rcases hki with rfl | rfl <;> rcases hlj with rfl | rfl
  · obtain ⟨_,h1,he1⟩ := pair_degree_two_iff.mp hp
    obtain ⟨_,h2,he2⟩ := pair_degree_two_iff.mp hq
    have := quadratic_base_unique h1 h2 he1 he2
    subst l
    rfl
  · exact (auxCross k l hp hq).elim
  · exact (auxCross l k hq hp).elim
  · obtain ⟨_,h1,he1⟩ := pair_degree_three_iff.mp hp
    obtain ⟨_,h2,he2⟩ := pair_degree_three_iff.mp hq
    have := cubic_base_unique h1 h2 (he1.trans he2.symm)
    subst l
    rfl

private theorem exactlyThree_iff_of_no_high_four {X n : ℕ} (hn : 3 ≤ n) (hX : n ≤ X)
    (hh : n ∉ highValues X 4) :
    n ∈ exactlyThree X ↔ n ∈ quadraticValues X ∪ cubicValues X := by
  simp only [exactlyThree,Finset.mem_filter,Finset.mem_Icc,Finset.mem_union,card_setA_exact hn hX]
  constructor
  · rintro ⟨_,hc⟩
    have hd : (pairsAt X n).card = 1 := by omega
    obtain ⟨⟨k,j⟩,hp⟩ := Finset.card_pos.mp (by omega : 0 < (pairsAt X n).card)
    have hj := pair_degree_le_three hp hh
    change j ≤ 3 at hj
    have hj' := (mem_pairsAt.mp hp).2.2.1
    have h : j=2 ∨ j=3 := by omega
    rcases h with rfl | rfl
    · obtain ⟨h1,h2,h3⟩ := pair_degree_two_iff.mp hp
      exact Or.inl (mem_quadraticValues.mpr ⟨h1,k,h2,h3⟩)
    · obtain ⟨h1,h2,h3⟩ := pair_degree_three_iff.mp hp
      exact Or.inr (mem_cubicValues.mpr ⟨h1,k,h2,h3⟩)
  · intro hl
    refine ⟨⟨by omega,hX⟩,?_⟩
    have hnonempty : (pairsAt X n).Nonempty := by
      rcases hl with hq | hc
      · obtain ⟨h1,k,h2,h3⟩ := mem_quadraticValues.mp hq
        exact ⟨(k,2),pair_degree_two_iff.mpr ⟨h1,h2,h3⟩⟩
      · obtain ⟨h1,k,h2,h3⟩ := mem_cubicValues.mp hc
        exact ⟨(k,3),pair_degree_three_iff.mpr ⟨h1,h2,h3⟩⟩
    have := Finset.card_pos.mpr hnonempty
    have := low_pairs_card_le_one hh
    omega

/-- Fourth and higher degrees contribute at most this many possible exceptions. -/
def remainder (X : ℕ) : ℕ := (Nat.nthRoot 4 X-1)*(Nat.log 2 X-3)

private theorem card_highPairs_four_le (X : ℕ) : (highPairs X 4).card ≤ remainder X := by
  simpa [remainder,show Nat.log 2 X + 1 - 4 = Nat.log 2 X - 3 by omega] using card_highPairs_le X 4

/-- The number with exactly three divisors differs from the sum of the
square-root and cube-root terms by at most the fourth-degree remainder,
plus one for the possible cubic endpoint. -/
theorem count_exactly_three_second (X : ℕ) :
    let N := (Nat.nthRoot 2 (X+1)-2)+(Nat.nthRoot 3 X-2)
    N ≤ (exactlyThree X).card + remainder X ∧
      (exactlyThree X).card ≤ N+1+remainder X := by
  let low := quadraticValues X ∪ cubicValues X
  have hsub : low \ highValues X 4 ⊆ exactlyThree X := by
    intro n h
    obtain ⟨hl,hh⟩ := Finset.mem_sdiff.mp h
    have hn : 3 ≤ n ∧ n ≤ X := by
      rcases Finset.mem_union.mp hl with hq | hc
      · obtain ⟨hX,k,hk,he⟩ := mem_quadraticValues.mp hq
        have hp : 3*k ≤ k^2 := by
          simpa [pow_two,mul_comm] using Nat.mul_le_mul_right k hk
        omega
      · obtain ⟨hX,k,hk,he⟩ := mem_cubicValues.mp hc
        have hle := (sz_strict (by omega : 2 ≤ k)).monotone (by decide : (1:ℕ) ≤ 3)
        rw [sz_one,he] at hle
        omega
    exact (exactlyThree_iff_of_no_high_four hn.1 hn.2 hh).mpr hl
  have hsup : exactlyThree X ⊆ low ∪ highValues X 4 := by
    intro n h
    have hn : 3 ≤ n ∧ n ≤ X := by
      simp only [exactlyThree,Finset.mem_filter,Finset.mem_Icc] at h
      have hne : n ≠ 2 := by
        rintro rfl
        exact (by decide : (setA 2).card ≠ 3) h.2
      omega
    by_cases hh : n ∈ highValues X 4
    · exact Finset.mem_union.mpr (Or.inr hh)
    · exact Finset.mem_union.mpr (Or.inl ((exactlyThree_iff_of_no_high_four hn.1 hn.2 hh).mp h))
  have hcard : low.card = (Nat.nthRoot 2 (X+1)-2)+(cubicValues X).card := by
    rw [Finset.card_union_of_disjoint (quadratic_cubic_disjoint X),card_quadraticValues]
  have hlo := Finset.card_le_card hsub
  have hup := Finset.card_le_card hsup
  have hsd := Finset.le_card_sdiff (highValues X 4) low
  have hun := Finset.card_union_le low (highValues X 4)
  have ht : (highValues X 4).card ≤ remainder X :=
    Finset.card_image_le.trans (card_highPairs_four_le X)
  obtain ⟨hc1,hc2⟩ := card_cubicValues_bounds X
  dsimp
  omega



private theorem card_degree_three_pairs (X : ℕ) :
    (highPairs X 3 \ highPairs X 4).card = (cubicValues X).card := by
  have membership (k : ℕ) :
      k ∈ cubicBases X ↔ 3 ≤ k ∧ chebyshevNat k 3 ≤ X := by
    simp only [cubicBases,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk,_⟩,hX⟩
      exact ⟨hk,hX⟩
    · rintro ⟨hk,hX⟩
      have hp := (lower_pow (k := k) (by omega) 3).trans hX
      have hr := (Nat.le_nthRoot_iff (by decide : (3:ℕ) ≠ 0)).2 hp
      exact ⟨⟨hk,by omega⟩,hX⟩
  have equality :
      highPairs X 3 \ highPairs X 4 = (cubicBases X).image (fun k => (k,3)) := by
    ext ⟨k,j⟩
    simp only [Finset.mem_sdiff,mem_highPairs (by decide : (3:ℕ) ≠ 0),
      mem_highPairs (by decide : (4:ℕ) ≠ 0),Finset.mem_image,membership,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hk,hj,hX⟩,hh⟩
      have hj' : j=3 := by by_contra e; exact hh ⟨hk,by omega,hX⟩
      subst j
      exact ⟨k,⟨hk,hX⟩,rfl,rfl⟩
    · rintro ⟨b,⟨hb,hX⟩,rfl,rfl⟩
      exact ⟨⟨hb,by decide,hX⟩,by omega⟩
  rw [equality,Finset.card_image_of_injOn]
  · symm
    apply Finset.card_image_of_injOn
    intro k hk l hl h
    obtain ⟨hk',_⟩ := (membership k).mp hk
    obtain ⟨hl',_⟩ := (membership l).mp hl
    have e : chebyshevNat k 3 = chebyshevNat l 3 := h
    apply cubic_base_unique hk' hl'
    rw [← sn_cast (by omega : 2 ≤ k),← sn_cast (by omega : 2 ≤ l),e]
  · intro k _ l _ hk
    exact congrArg Prod.fst hk

open scoped BigOperators in
/-- The first moment with the degree-two and degree-three terms exposed. -/
theorem sum_card_eq_second (X : ℕ) :
    (∑ n ∈ Finset.Icc 3 X, (setA n).card) =
      2*(X-2) + (quadraticValues X).card + (cubicValues X).card + (highPairs X 4).card := by
  have hsub : highPairs X 4 ⊆ highPairs X 3 := by
    rintro ⟨k,j⟩ h
    obtain ⟨hk,hj,hv⟩ := (mem_highPairs (by decide : (4:ℕ) ≠ 0)).mp h
    exact (mem_highPairs (by decide : (3:ℕ) ≠ 0)).mpr ⟨hk,by omega,hv⟩
  have hsplit := Finset.card_sdiff_add_card_eq_card hsub
  rw [card_degree_three_pairs] at hsplit
  rw [sum_card_eq,← hsplit]
  omega

open scoped BigOperators in
/-- Explicit two-sided error for the first moment. Dividing by the number
of terms gives the terms of orders X^(-1/2) and X^(-2/3) in the mean. -/
theorem sum_card_bounds_second (X : ℕ) :
    let N := 2*(X-2)+(Nat.nthRoot 2 (X+1)-2)+(Nat.nthRoot 3 X-2)
    N ≤ (∑ n ∈ Finset.Icc 3 X, (setA n).card) ∧
      (∑ n ∈ Finset.Icc 3 X, (setA n).card) ≤ N+1+remainder X := by
  obtain ⟨hc1,hc2⟩ := card_cubicValues_bounds X
  have hh := card_highPairs_four_le X
  rw [sum_card_eq_second,card_quadraticValues]
  dsimp
  omega


private theorem linear_le_pow (m : ℕ) (hm : 8 ≤ m) : 12*m ≤ 2^m := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 8+(t+1) = (8+t)+1 by omega, pow_succ]
    omega

/-- Exact cardinality three occurs for arbitrarily large integers. -/
theorem exists_above_with_exactly_three (L : ℕ) :
    ∃ n : ℕ, L < n ∧ (setA n).card = 3 := by
  let m := max 8 (L+1)
  let Y : ℕ := 2^m
  let X : ℕ := Y^6
  have hm : 8 ≤ m := le_max_left _ _
  have hmL : L+1 ≤ m := le_max_right _ _
  have hY : 12*m ≤ Y := linear_le_pow m hm
  have hroot2 : Y^3 ≤ Nat.nthRoot 2 (X+1) := by
    apply (Nat.le_nthRoot_iff (by decide : (2:ℕ) ≠ 0)).2
    rw [← pow_mul]
    exact Nat.le_succ X
  have hroot3 : Nat.nthRoot 3 X = Y^2 := by
    change Nat.nthRoot 3 (Y^6) = Y^2
    rw [show Y^6 = (Y^2)^3 by rw [← pow_mul Y 2 3], Nat.nthRoot_pow (by decide)]
  have hlog : Nat.log 2 X = 6*m := by
    change Nat.log 2 ((2^m)^6) = 6*m
    rw [← pow_mul, Nat.log_pow (by decide), Nat.mul_comm]
  have hroot4 : Nat.nthRoot 4 X ≤ Y^2 := by
    rw [← hroot3]
    apply (Nat.le_nthRoot_iff (by decide : (3:ℕ) ≠ 0)).2
    have hp : (Nat.nthRoot 4 X)^4 ≤ X :=
      Nat.pow_nthRoot_le_iff.2 (Or.inl (by decide))
    by_cases h : Nat.nthRoot 4 X = 0
    · simp [h]
    · exact (Nat.pow_le_pow_right (by omega) (by decide : (3:ℕ) ≤ 4)).trans hp
  have hle : remainder X ≤ Y^2*(6*m) := by
    unfold remainder
    rw [hlog]
    exact Nat.mul_le_mul ((Nat.sub_le _ _).trans hroot4) (Nat.sub_le _ _)
  have ht := (count_exactly_three_second X).1
  have h1 : Y^2*(6*m)+Y^2*(6*m) ≤ Y^3 := by
    rw [← mul_add, pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have h2 : L+4 ≤ Y^2*(6*m) := by
    have hpos : 1 ≤ Y^2 := Nat.one_le_pow _ _ (by omega)
    exact (by omega : L+4 ≤ 6*m).trans (by simpa using Nat.mul_le_mul_right (6*m) hpos)
  by_contra hn
  push Not at hn
  have hsub : exactlyThree X ⊆ Finset.range (L+1) := by
    intro n hn'
    have hc := (Finset.mem_filter.mp hn').2
    exact Finset.mem_range.mpr (by have := hn n; omega)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  omega


theorem infinitely_many_exactly_three : {n : ℕ | (setA n).card = 3}.Infinite := by
  intro hf
  let s := hf.toFinset
  obtain ⟨n, hn, hcard⟩ := exists_above_with_exactly_three (s.sup id)
  have hn' : n ∈ s := hf.mem_toFinset.mpr hcard
  exact (not_lt_of_ge (Finset.le_sup (f := id) hn')) hn


end OMA.CherukupallyCount

#print axioms OMA.CherukupallyCount.count_exactly_three_second
#print axioms OMA.CherukupallyCount.exists_above_with_exactly_three
#print axioms OMA.CherukupallyCount.infinitely_many_exactly_three
#print axioms OMA.CherukupallyCount.degree_two_ne_degree_three
#print axioms OMA.CherukupallyCount.sum_card_eq_second
#print axioms OMA.CherukupallyCount.sum_card_bounds_second
#print axioms OMA.CherukupallyCount.card_highPairs_le

