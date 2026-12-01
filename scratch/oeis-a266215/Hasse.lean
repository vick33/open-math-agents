import Mathlib

namespace A266215Local

/-- Solutions to every power-of-two congruence. -/
def LocalTwo (n : ℤ) : Prop :=
  ∀ k : ℕ, ∃ y z : ℤ, (2 : ℤ) ^ k ∣ y ^ 4 + z ^ 2 - n

/-- The nonzero final hexadecimal digit after deleting trailing zeroes. -/
def GoodDigit (n : ℤ) : Prop :=
  n % 16 = 1 ∨ n % 16 = 2 ∨ n % 16 = 4 ∨ n % 16 = 5 ∨ n % 16 = 9 ∨ n % 16 = 10

private theorem square_lift (a : ℤ) (ha : a % 8 = 1) (k : ℕ) :
    ∃ t : ℤ, t % 2 = 1 ∧ 8 * (2 : ℤ) ^ k ∣ t ^ 2 - a := by
  induction k with
  | zero =>
    exact ⟨1, by decide, by simp; omega⟩
  | succ k ih =>
    obtain ⟨t, ht, c, hc⟩ := ih
    obtain ⟨s, hs⟩ : ∃ s : ℤ, t = 2 * s + 1 := ⟨t / 2, by omega⟩
    refine ⟨t + 4 * 2 ^ k * c, by rw [mul_assoc]; omega, ?_⟩
    refine ⟨c * (s + 1) + 2 ^ k * c ^ 2, ?_⟩
    rw [pow_succ]
    linear_combination hc + (8 * 2 ^ k * c) * hs

private theorem fourth_lift (a : ℤ) (ha : a % 16 = 1) (k : ℕ) :
    ∃ t : ℤ, t % 2 = 1 ∧ 16 * (2 : ℤ) ^ k ∣ t ^ 4 - a := by
  induction k with
  | zero =>
    exact ⟨1, by decide, by simp; omega⟩
  | succ k ih =>
    obtain ⟨t, ht, c, hc⟩ := ih
    obtain ⟨s, hs⟩ : ∃ s : ℤ, t ^ 3 = 2 * s + 1 := by
      have h : Odd t := Int.odd_iff.mpr ht
      obtain ⟨s, hs⟩ := h.pow (n := 3)
      exact ⟨s, by omega⟩
    refine ⟨t + 4 * 2 ^ k * c, by rw [mul_assoc]; omega, ?_⟩
    refine ⟨c * (s + 1) + 3 * 2 ^ k * t ^ 2 * c ^ 2 +
      8 * (2 ^ k) ^ 2 * t * c ^ 3 + 8 * (2 ^ k) ^ 3 * c ^ 4, ?_⟩
    rw [pow_succ]
    linear_combination hc + (16 * 2 ^ k * c) * hs

private theorem square_exists {a : ℤ} (ha : a % 8 = 1) (k : ℕ) :
    ∃ t : ℤ, (2 : ℤ) ^ k ∣ t ^ 2 - a := by
  obtain ⟨t, _, c, hc⟩ := square_lift a ha k
  exact ⟨t, 8*c, by linear_combination hc⟩

private theorem fourth_exists {a : ℤ} (ha : a % 16 = 1) (k : ℕ) :
    ∃ t : ℤ, (2 : ℤ) ^ k ∣ t ^ 4 - a := by
  obtain ⟨t, _, c, hc⟩ := fourth_lift a ha k
  exact ⟨t, 16*c, by linear_combination hc⟩

theorem goodDigit_local {a : ℤ} (ha : GoodDigit a) : LocalTwo a := by
  intro k
  rcases ha with h | h | h | h | h | h
  · obtain ⟨t,ht⟩ := square_exists (a := a) (by omega) k
    exact ⟨0,t,by simpa using ht⟩
  · obtain ⟨t,c,hc⟩ := square_exists (a := a-1) (by omega) k
    exact ⟨1,t,c,by linear_combination hc⟩
  · by_cases hh : a / 4 % 8 = 1
    · obtain ⟨t,c,hc⟩ := square_exists hh k
      have he : a = 4 * (a / 4) := by omega
      exact ⟨0,2*t,4*c,by linear_combination 4 * hc - he⟩
    · obtain ⟨t,c,hc⟩ := square_exists (a := a/4-4) (by omega) k
      have he : a = 4 * (a / 4) := by omega
      exact ⟨2,2*t,4*c,by linear_combination 4 * hc - he⟩
  · obtain ⟨t,c,hc⟩ := fourth_exists (a := a-4) (by omega) k
    exact ⟨t,2,c,by linear_combination hc⟩
  · obtain ⟨t,ht⟩ := square_exists (a := a) (by omega) k
    exact ⟨0,t,by simpa using ht⟩
  · obtain ⟨t,c,hc⟩ := square_exists (a := a-1) (by omega) k
    exact ⟨1,t,c,by linear_combination hc⟩


private theorem digit_table (u v : ZMod 16) :
    let r := u ^ 4 + v ^ 2
    (r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 9 ∨ r.val = 10) ∧
    (r.val = 0 → u.val % 2 = 0 ∧ v.val % 4 = 0) := by
  revert u v
  decide

private theorem residue_eq {y z a : ℤ} (h : (16 : ℤ) ∣ y ^ 4 + z ^ 2 - a) :
    (y : ZMod 16) ^ 4 + (z : ZMod 16) ^ 2 = (a : ZMod 16) := by
  symm
  exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub a (y ^ 4 + z ^ 2) 16).2 h

theorem local_digit {a : ℤ} (h : LocalTwo a) : 16 ∣ a ∨ GoodDigit a := by
  obtain ⟨y,z,hr⟩ := h 4
  have he := residue_eq (by simpa using hr)
  have ht := (digit_table (y : ZMod 16) (z : ZMod 16)).1
  rw [he] at ht
  have hv := ZMod.val_intCast (n := 16) a
  unfold GoodDigit
  omega

theorem local_mul_sixteen (a : ℤ) : LocalTwo (16 * a) ↔ LocalTwo a := by
  constructor
  · intro h k
    obtain ⟨y,z,c,hc⟩ := h (k+4)
    rw [pow_add] at hc
    norm_num at hc
    have hh : (16 : ℤ) ∣ y^4 + z^2 - 16*a := ⟨2^k*c, by linear_combination hc⟩
    have he := residue_eq hh
    have hn : ((16 * a : ℤ) : ZMod 16) = 0 := by rw [Int.cast_mul, show ((16 : ℤ) : ZMod 16) = 0 by decide, zero_mul]
    have ht := (digit_table (y : ZMod 16) (z : ZMod 16)).2 (by rw [he, hn]; decide)
    have hy := ZMod.val_intCast (n := 16) y
    have hz := ZMod.val_intCast (n := 16) z
    obtain ⟨u,hu⟩ : ∃ u : ℤ, y = 2*u := ⟨y/2, by omega⟩
    obtain ⟨v,hv⟩ : ∃ v : ℤ, z = 4*v := ⟨z/4, by omega⟩
    refine ⟨u,v,c,?_⟩
    rw [hu,hv] at hc
    nlinarith only [hc]
  · intro h k
    obtain ⟨y,z,c,hc⟩ := h k
    exact ⟨2*y,4*z,16*c,by linear_combination 16*hc⟩

/-- Exact solubility over every 2-power. Remove factors of 16 and test one digit. -/
theorem local_iff_digit (n : ℕ) (hn : 0 < n) :
    LocalTwo n ↔ ∃ k : ℕ, ∃ d : ℕ, n = 16^k*d ∧ GoodDigit d := by
  constructor
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h
      rcases local_digit h with hdiv | hd
      · have : 16 ∣ n := by exact_mod_cast hdiv
        obtain ⟨m, hm⟩ := this
        have hp : 0 < m := by omega
        have hlt : m < n := by omega
        have hmLoc : LocalTwo m := (local_mul_sixteen m).1 (by simpa [hm] using h)
        obtain ⟨k,d,he,hd⟩ := ih m hlt hp hmLoc
        exact ⟨k+1,d,by rw [hm,he,pow_succ]; ring,hd⟩
      · exact ⟨0,n,by simp,hd⟩
  · rintro ⟨k,d,rfl,hd⟩
    have hdpos : 0 < d := Nat.pos_of_mul_pos_left hn
    induction k with
    | zero => simpa using goodDigit_local hd
    | succ k ih =>
      have hi := ih (by positivity)
      rw [pow_succ', mul_assoc]
      push_cast
      simpa using (local_mul_sixteen _).2 hi


/-- Sums of two ordinary squares in the nonnegative integers. -/
def TwoSquares (n : ℕ) : Prop := ∃ a b : ℕ, n = a^2 + b^2

private theorem twoSquares_factorization {n : ℕ} (hn : 0 < n) :
    TwoSquares n ↔ ∀ p : ℕ, p.Prime → p%4 = 3 → Even (n.factorization p) := by
  rw [TwoSquares, Nat.eq_sq_add_sq_iff]
  constructor
  · intro h p hp h4
    by_cases hd : p ∣ n
    · rw [Nat.factorization_def n hp]
      exact h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩) h4
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · intro h p hp h4
    obtain ⟨hprime,_,_⟩ := Nat.mem_primeFactors.mp hp
    rw [← Nat.factorization_def n hprime]
    exact h p hprime h4

theorem twoSquares_scaled_coprime {g a b : ℕ} (hg : 0 < g) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    TwoSquares (g^2 * (a*b)) ↔ TwoSquares a ∧ TwoSquares b := by
  have aux {p : ℕ} (hp : p.Prime) (h1 : p ∣ a) : ¬p ∣ b := by
    intro h2
    have hh := Nat.dvd_gcd h1 h2
    rw [hab.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  rw [twoSquares_factorization (by positivity),twoSquares_factorization ha,twoSquares_factorization hb]
  simp only [Nat.factorization_mul (show g^2 ≠ 0 by positivity) (show a*b ≠ 0 by positivity),
    Nat.factorization_mul ha.ne' hb.ne', Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul]
  constructor
  · intro h
    constructor
    · intro p hp h4
      specialize h p hp h4
      by_cases h1 : p ∣ a
      · rw [Nat.factorization_eq_zero_of_not_dvd (aux hp h1)] at h
        obtain ⟨c,hc⟩ := h
        exact ⟨c - g.factorization p, by omega⟩
      · simp [Nat.factorization_eq_zero_of_not_dvd h1]
    · intro p hp h4
      specialize h p hp h4
      by_cases h1 : p ∣ a
      · simp [Nat.factorization_eq_zero_of_not_dvd (aux hp h1)]
      · rw [Nat.factorization_eq_zero_of_not_dvd h1] at h
        obtain ⟨c,hc⟩ := h
        exact ⟨c - g.factorization p, by omega⟩
  · rintro ⟨h1,h2⟩ p hp h4
    obtain ⟨u,hu⟩ := h1 p hp h4
    obtain ⟨v,hv⟩ := h2 p hp h4
    exact ⟨g.factorization p + u + v, by omega⟩

/-- Write x=t+1. Dividing the two cyclotomic factors by gcd(t,3)
gives an exact test of the sum-of-two-squares relaxation. -/
theorem cyclotomic_norm_test (t : ℕ) (ht : 0 < t) :
    let g := t.gcd 3
    TwoSquares ((t+1)^3-1) ↔ TwoSquares (t/g) ∧ TwoSquares ((t^2+3*t+3)/g) := by
  dsimp only
  let q := t^2 + 3*t + 3
  have hq : 0 < q := by dsimp [q]; positivity
  have hG : t.gcd q = t.gcd 3 := by
    rw [show q = 3 + t*(t+3) by dsimp [q]; ring, Nat.gcd_add_mul_left_right]
  let g := t.gcd 3
  have hg : 0 < g := Nat.gcd_pos_of_pos_left 3 ht
  have hgt : g * (t / g) = t := Nat.mul_div_cancel' (Nat.gcd_dvd_left t 3)
  have hgq : g * (q / g) = q := Nat.mul_div_cancel' (by simpa only [g, ← hG] using Nat.gcd_dvd_right t q)
  have h1 : 0 < t/g := Nat.pos_of_mul_pos_left (hgt.symm ▸ ht)
  have h2 : 0 < q/g := Nat.pos_of_mul_pos_left (hgq.symm ▸ hq)
  have hcp : (t/g).Coprime (q/g) := by
    change (t/(t.gcd 3)).Coprime (q/(t.gcd 3))
    rw [←hG]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left q ht)
  have hmul : (t+1)^3-1 = g^2*(t/g*(q/g)) := by
    calc
      _ = t*q := by
        dsimp [q]
        rw [show (t+1)^3 = t*(t^2+3*t+3)+1 by ring]
        omega
      _ = (g*(t/g))*(g*(q/g)) := congrArg₂ (·*·) hgt.symm hgq.symm
      _ = _ := by ring
  change TwoSquares ((t+1)^3-1) ↔ TwoSquares (t/g) ∧ TwoSquares (q/g)
  rw [hmul]
  exact twoSquares_scaled_coprime hg h1 h2 hcp

end A266215Local


namespace A266215Field
open Polynomial

private theorem nonsquare_power {p : ℕ} [Fact p.Prime] {a : ZMod p}
    (h : ¬ IsSquare a) : a^(p/2) = -1 := by
  have ha : a ≠ 0 := by rintro rfl; exact h IsSquare.zero
  exact (ZMod.pow_div_two_eq_neg_one_or_one p ha).resolve_left (fun hh => h ((ZMod.euler_criterion p ha).2 hh))

/-- Over F_p with p>5 and i²=-1, every element is a fourth power plus a square,
with a nonzero coordinate. The proof uses the split conic and the coefficient of X². -/
theorem quartic_square_split {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (hi : IsSquare (-1 : ZMod p)) (n : ZMod p) :
    ∃ y z : ZMod p, y^4+z^2=n ∧ (y ≠ 0 ∨ z ≠ 0) := by
  obtain ⟨i,hi⟩ := hi
  have hi2 : i^2 = -1 := by rw [pow_two]; exact hi.symm
  have hi0 : i ≠ 0 := by intro h; simp [h] at hi2
  have h20 : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  by_cases hn : n=0
  · exact ⟨1,i,by simp [hi2,hn], Or.inl one_ne_zero⟩
  by_cases hs : IsSquare n
  · obtain ⟨v,hv⟩ := hs
    exact ⟨0,v,by simpa [pow_two] using hv.symm,Or.inr (by intro h; simp [h] at hv; contradiction)⟩
  by_contra! hnone
  let h := p/2
  have hpOdd := (Fact.out : p.Prime).eq_two_or_odd
  have hp2 : 2*h = p-1 := by dsimp [h]; omega
  have hh : 2 < h := by dsimp [h]; omega
  have hh' : h < p := by dsimp [h]; omega
  have hneg : ∀ t : ZMod p, t ≠ 0 → (t^2+n)^h = -(2*t)^h := by
    intro t ht
    let a := (t^2+n)/(2*t)
    let b := (t^2-n)/(2*i*t)
    have hcircle : a^2+b^2=n := by
      dsimp [a,b]
      field_simp
      linear_combination (t^2+n)^2 * hi2 - 4*n*t^2 * hi2
    have hna : ¬ IsSquare a := by
      rintro ⟨y,hy⟩
      have he : y^4+b^2=n := by rw [hy] at hcircle; convert hcircle using 1; ring
      have hzero := hnone y b he
      rw [hzero.1,hzero.2] at he
      simp at he
      exact hn he.symm
    have he := nonsquare_power hna
    change ((t^2+n)/(2*t))^h = -1 at he
    rw [div_pow, div_eq_iff (pow_ne_zero _ (mul_ne_zero h20 ht))] at he
    simpa using he
  let P : (ZMod p)[X] := (X^2 + C n)^h + C ((2:ZMod p)^h)*X^h - X^(p-1) + 1
  have heval (t : ZMod p) : P.eval t = 0 := by
    dsimp [P]
    simp only [eval_sub,eval_add,eval_pow,eval_X,eval_C,eval_mul,eval_one]
    by_cases ht : t=0
    · subst t
      simp [show h ≠ 0 by omega,show p-1 ≠ 0 by omega,show n^h = -1 from nonsquare_power hs]
    · have he := hneg t ht
      rw [mul_pow] at he
      rw [he,ZMod.pow_card_sub_one_eq_one ht]
      ring
  have hdeg : P.natDegree < p := by
    dsimp [P]
    compute_degree; omega
  have hz : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (f:=id) Function.injective_id heval (by simpa using hdeg)
  have hc := congrArg (fun Q : (ZMod p)[X] => Q.coeff 2) hz
  have hco : ((X^2+C n)^h : (ZMod p)[X]).coeff 2 = n^(h-1)*(h : ZMod p) := by
    have he := Polynomial.coeff_expand_mul (R:=ZMod p) (by decide : 0 < 2)
      ((X+C n)^h) 1
    simpa [Polynomial.coeff_X_add_C_pow] using he
  have hcoef : n^(h-1)*(h : ZMod p) = 0 := by
    change (((X^2 + C n)^h + C ((2:ZMod p)^h)*X^h - X^(p-1) + 1 : (ZMod p)[X]).coeff 2) = 0 at hc
    rw [coeff_add,coeff_sub,coeff_add,hco,coeff_C_mul,coeff_X_pow,coeff_X_pow] at hc
    have hone : (1 : (ZMod p)[X]).coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by simp)
    simp only [hone,if_neg (show 2 ≠ h by omega),
      if_neg (show 2 ≠ p-1 by omega),mul_zero,add_zero,sub_zero] at hc
    exact hc
  have hcast : (h : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hh'
  exact (mul_ne_zero (pow_ne_zero _ hn) hcast) hcoef


private theorem lift_integer_root {p : ℕ} [Fact p.Prime] (f : ℤ[X]) (a : ℤ)
    (hf : ((f.eval a : ℤ) : ZMod p) = 0)
    (hd : ((f.derivative.eval a : ℤ) : ZMod p) ≠ 0) (k : ℕ) :
    ∃ b : ℤ, ((f.derivative.eval b : ℤ) : ZMod p) ≠ 0 ∧ (p : ℤ)^(k+1) ∣ f.eval b := by
  induction k with
  | zero => exact ⟨a,hd,by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hf⟩
  | succ k ih =>
    obtain ⟨b,hb,c,hc⟩ := ih
    let d := f.derivative.eval b
    let M := (p : ℤ)^(k+1)
    let w : ZMod p := -(c : ZMod p)/(d : ZMod p)
    let t : ℤ := w.val
    have ht : (t : ZMod p) = w := by simp [t]
    have hn : (d : ZMod p) ≠ 0 := hb
    have hz : ((c+d*t : ℤ) : ZMod p)=0 := by
      push_cast
      rw [ht]
      dsimp [w]
      field_simp
      ring
    obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz
    obtain ⟨e,he⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add b (M*t)
    have hm : M = (p : ℤ)^k*p := pow_succ _ _
    change f.eval b = M*c at hc
    change e * (M*t)^2 + d * (M*t) + f.eval b = _ at he
    refine ⟨b+M*t, ?_, ?_⟩
    · have hpb : (p : ℤ) ∣ (b+M*t)-b := ⟨(p:ℤ)^k*t, by rw [hm]; ring⟩
      have hh := hpb.trans (Polynomial.sub_dvd_eval_sub (b+M*t) b f.derivative)
      have hd' := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).2 hh
      exact hd'.symm ▸ hb
    · refine ⟨v+e*(p:ℤ)^k*t^2, ?_⟩
      change f.eval (b+M*t) = M*p*_
      rw [←he,hc]
      linear_combination M*hv + (e*M*t^2)*hm

/-- A nonsingular solution over an odd prime field lifts to every prime power. -/
theorem lift_quartic_square {p : ℕ} [Fact p.Prime] (hp : 2 < p) (n : ℤ)
    (h : ∃ a b : ZMod p, a^4+b^2=(n : ZMod p) ∧ (a≠0 ∨ b≠0)) (k : ℕ) :
    ∃ y z : ℤ, (p : ℤ)^k ∣ y^4+z^2-n := by
  obtain ⟨a,b,he,hn⟩ := h
  have two : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  have four : (4 : ZMod p) ≠ 0 := by simpa [show (4 : ZMod p) = 2*2 by norm_num] using mul_ne_zero two two
  have hdiv : (p:ℤ)^k ∣ (p:ℤ)^(k+1) := ⟨p, pow_succ _ _⟩
  let aa : ℤ := a.val
  let bb : ℤ := b.val
  have haa : (aa : ZMod p) = a := by simp [aa]
  have hbb : (bb : ZMod p) = b := by simp [bb]
  rcases hn with ha | hb
  · let f : ℤ[X] := X^4+C (bb^2-n)
    have hf : ((f.eval aa : ℤ) : ZMod p) = 0 := by
      simp only [f,eval_add,eval_pow,eval_X,eval_C,Int.cast_add,Int.cast_pow,Int.cast_sub,haa,hbb]
      linear_combination he
    have hd : ((f.derivative.eval aa : ℤ) : ZMod p) ≠ 0 := by
      dsimp only [f]
      rw [derivative_add,derivative_C,add_zero,derivative_X_pow]
      simpa [haa] using mul_ne_zero four (pow_ne_zero 3 ha)
    obtain ⟨y,_,hy⟩ := lift_integer_root f aa hf hd k
    exact ⟨y,bb,hdiv.trans (by simpa only [f,eval_add,eval_pow,eval_X,eval_C,add_sub_assoc] using hy)⟩
  · let f : ℤ[X] := X^2+C (aa^4-n)
    have hf : ((f.eval bb : ℤ) : ZMod p) = 0 := by
      simp only [f,eval_add,eval_pow,eval_X,eval_C,Int.cast_add,Int.cast_pow,Int.cast_sub,haa,hbb]
      linear_combination he
    have hd : ((f.derivative.eval bb : ℤ) : ZMod p) ≠ 0 := by
      dsimp only [f]
      rw [derivative_add,derivative_C,add_zero,derivative_X_pow]
      simpa [hbb] using mul_ne_zero two hb
    obtain ⟨z,_,hz⟩ := lift_integer_root f bb hf hd k
    exact ⟨aa,z,hdiv.trans (by simpa only [f,eval_add,eval_pow,eval_X,eval_C,←add_sub_assoc,add_comm] using hz)⟩


/-- In a prime field with p≡3 (mod 4), every square is a fourth power.
The exponent (p+1)/4 works also at zero. -/
theorem quartic_of_square_inert {p : ℕ} [Fact p.Prime] (hp : p%4=3) (a : ZMod p) :
    (a^((p+1)/4))^4 = a^2 := by
  rw [←pow_mul,show (p+1)/4*4 = p+1 by omega,pow_succ,ZMod.pow_card,pow_two]

private theorem norm_nonzero {p : ℕ} [Fact p.Prime] (hp : p%4=3)
    {u v : ZMod p} (hne : u≠0 ∨ v≠0) : u^2+v^2 ≠ 0 := by
  intro h
  have he : u^2 = -v^2 := by linear_combination h
  rcases hne with hu | hv
  · exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq hu he) hp
  · exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hv he) hp

private theorem mod_five : ∀ t : ZMod 5, ∃ y z : ZMod 5,
    y^4+z^2=(3*t^2)^3-1 ∧ (y≠0 ∨ z≠0) := by decide

/-- Each Pell fiber x=3t²=b²+2 passes all odd prime-power tests. -/
theorem pell_odd_prime_power (b t : ℤ) (hb : b^2+2=3*t^2)
    {p : ℕ} [Fact p.Prime] (hp : 2<p) (k : ℕ) :
    ∃ y z : ℤ, (p:ℤ)^k ∣ y^4+z^2-((3*t^2)^3-1) := by
  apply lift_quartic_square hp
  have hB : (b:ZMod p)^2+2=3*(t:ZMod p)^2 := by simpa using congrArg (fun z : ℤ => (z : ZMod p)) hb
  push_cast
  let T := (t:ZMod p)
  let B := (b:ZMod p)
  let xx := 3*T^2
  change ∃ y z : ZMod p, y^4+z^2 = xx^3-1 ∧ (y≠0 ∨ z≠0)
  by_cases h5 : p=5
  · subst p
    exact mod_five T
  by_cases h3 : p%4=3
  · have hx : B^2+2=xx := hB
    have h1 : B^2+1≠0 := by simpa using norm_nonzero h3 (u:=B) (v:=1) (Or.inr one_ne_zero)
    have h2 : (xx-1)^2+(3*T)^2 ≠ 0 := by
      apply norm_nonzero h3
      by_contra! h
      have hh : xx=0 := by dsimp [xx]; linear_combination T*h.2
      simpa [hh] using h.1
    have hf : (B^2+1)*((xx-1)^2+(3*T)^2)=xx^3-1 := by
      rw [show B^2+1 = xx-1 by linear_combination hx]
      dsimp [xx]
      ring
    let a := B*(xx-1) - 3*T
    let c := (xx-1)+B*(3*T)
    have hnorm : a^2+c^2=xx^3-1 := by
      dsimp [a,c]; linear_combination hf
    let y := a^((p+1)/4)
    refine ⟨y,c,by simpa only [y,quartic_of_square_inert h3] using hnorm,?_⟩
    by_contra! h
    have hh := quartic_of_square_inert h3 a
    change y^4=a^2 at hh
    rw [h.1] at hh
    have hz : xx^3-1=0 := by rw [←hnorm,←hh,h.2]; ring
    exact mul_ne_zero h1 h2 (hf.trans hz)
  · have hp5 : 5<p := by
      have hpr : p.Prime := Fact.out
      by_contra! h; interval_cases p <;> norm_num at *
    exact quartic_square_split hp5 (ZMod.exists_sq_eq_neg_one_iff.mpr h3) _

end A266215Field

namespace A266215Fiber
open A266215Local A266215Field


/-- The locally soluble fiber condition, for every positive modulus. -/
def Everywhere (x : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ y z : ZMod m, y^4+z^2+1=(x : ZMod m)^3

private theorem from_powers (x : ℕ)
    (h : ∀ p : ℕ, p.Prime → ∀ k : ℕ, ∃ y z : ZMod (p^k), y^4+z^2+1=(x : ZMod (p^k))^3) :
    Everywhere x := by
  intro m
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp => exact fun _ => h p hp k
  | coprime a b ha hb hcop ih1 ih2 =>
    intro _
    obtain ⟨y,z,he⟩ := ih1 (by omega)
    obtain ⟨u,v,hf⟩ := ih2 (by omega)
    let e := ZMod.chineseRemainder hcop
    refine ⟨e.symm (y,u),e.symm (z,v),e.injective ?_⟩
    simp only [map_add,map_pow,map_one,map_natCast,RingEquiv.apply_symm_apply]
    exact Prod.ext he hf

theorem pell_everywhere (b t : ℕ) (hb : b^2+2=3*t^2) (ht : t%2=1) :
    Everywhere (3*t^2) := by
  apply from_powers
  intro p hp k
  have : Fact p.Prime := ⟨hp⟩
  let n : ℤ := (3*(t:ℤ)^2)^3-1
  have hl : ∃ y z : ℤ, (p:ℤ)^k ∣ y^4+z^2-n := by
    rcases hp.eq_two_or_odd with rfl | ho
    · have hodd : (t:ℤ)%2=1 := by exact_mod_cast ht
      have h16 : n%16=2 ∨ n%16=10 := by
        have r : ∀ u : ZMod 16, u.val%2=1 →
            ((3*u^2)^3-1).val=2 ∨ ((3*u^2)^3-1).val=10 := by decide
        have hv := ZMod.val_intCast (n:=16) (t:ℤ)
        have hcast : ((n:ℤ):ZMod 16) = (3*((t:ℕ):ZMod 16)^2)^3-1 := by simp [n]
        have hvn := ZMod.val_intCast (n:=16) n
        rw [hcast] at hvn
        have hh := r (t:ZMod 16) (by push_cast at hv; omega)
        omega
      exact goodDigit_local (by unfold GoodDigit; omega) k
    · apply pell_odd_prime_power (b:ℤ) (t:ℤ) (by exact_mod_cast hb) (p:=p) (by have := hp.two_le; omega) k
  obtain ⟨y,z,hy⟩ := hl
  have hh : (((y^4+z^2-n : ℤ) : ZMod (p^k)))=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by simpa using hy)
  refine ⟨y,z,?_⟩
  push_cast [n] at hh ⊢
  linear_combination hh

/-- The Pell sequence used in desk note #685062, with oddness and growth. -/
private def pell : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | k+1 => let (b,t) := pell k; (2*b+3*t,b+2*t)

private theorem pell_invariants (k : ℕ) :
    let (b,t) := pell k
    b^2+2=3*t^2 ∧ b%2=1 ∧ t%2=1 ∧ k+1 ≤ t := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨b,t,he⟩ : ∃ b t, pell k = (b,t) := ⟨(pell k).1,(pell k).2,rfl⟩
    rw [he] at ih
    rcases ih with ⟨hi,hb,ht,hg⟩
    simp only [pell,he]
    exact ⟨by nlinarith only [hi],by omega,by omega,by omega⟩

theorem infinite_everywhere : {x : ℕ | Everywhere x}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨b,t,he⟩ : ∃ b t, pell B=(b,t) := ⟨(pell B).1,(pell B).2,rfl⟩
  have hi := pell_invariants B
  rw [he] at hi
  rcases hi with ⟨h,_,ht,hg⟩
  exact ⟨3*t^2, pell_everywhere b t h ht, by nlinarith only [hg, Nat.le_self_pow (by decide : 2 ≠ 0) t]⟩

private theorem no_solution_363 : ¬∃ y z : ℕ, 363^3=y^4+z^2+1 := by
  rintro ⟨y,z,h⟩
  have hy : y < 84 := by
    by_contra! hle
    have hu := Nat.pow_le_pow_left hle 4
    norm_num at hu h
    omega
  have hc : ∀ y : Fin 84,
      let r : ℕ := 363^3-1-y.val^4
      r.sqrt^2 ≠ r := by
    intro u
    fin_cases u <;> norm_num
  have hh := hc ⟨y,hy⟩
  change (363^3-1-y^4 : ℕ).sqrt^2 ≠ 363^3-1-y^4 at hh
  rw [show (363^3-1-y^4 : ℕ) = z^2 by omega, Nat.sqrt_eq'] at hh
  exact hh rfl

/-- Positive real solubility and solubility at every finite modulus do not
guarantee an integral representation, even inside the explicit Pell family. -/
theorem hasse_failure_363 : Everywhere 363 ∧
    (∃ y z : ℝ, 0<y ∧ 0<z ∧ 363^3 = y^4+z^2+1) ∧
    ¬∃ y z : ℕ, 363^3=y^4+z^2+1 := by
  refine ⟨pell_everywhere 19 11 (by decide) (by decide), ?_, no_solution_363⟩
  exact ⟨1,Real.sqrt (363^3-2),by norm_num,Real.sqrt_pos.mpr (by norm_num), by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩


theorem everywhere_131 : Everywhere 131 := by
  apply from_powers
  intro p hp k
  have : Fact p.Prime := ⟨hp⟩
  have hl : ∃ y z : ℤ, (p:ℤ)^k ∣ y^4+z^2-2248090 := by
    rcases hp.eq_two_or_odd with rfl | ho
    · exact goodDigit_local (a:=2248090) (by right; right; right; right; right; decide) k
    apply lift_quartic_square (by have := hp.two_le; omega)
    by_cases h5 : p=5
    · subst p
      refine ⟨1,2,?_,Or.inl one_ne_zero⟩
      change (1:ZMod 5)^4+2^2=2248090
      have hh := (ZMod.natCast_eq_natCast_iff' 5 2248090 5).2 (by decide)
      convert hh using 1 <;> norm_num
    by_cases h3 : p%4=3
    · let y : ZMod p := 1499^((p+1)/4)
      have hh : y^4=(1499:ZMod p)^2 := quartic_of_square_inert h3 _
      refine ⟨y,33,?_,?_⟩
      · rw [hh]; norm_num
      · by_contra! h
        have hsq : (1499:ZMod p)^2=0 := by rw [←hh,h.1]; norm_num
        have ha : (1499:ZMod p)=0 := by by_contra hf; exact pow_ne_zero 2 hf hsq
        have he : (26:ZMod p)*1499-1181*33=1 := by norm_num
        rw [ha,h.2] at he
        simp at he
    · have hp5 : 5<p := by by_contra! h; interval_cases p <;> norm_num at *
      exact quartic_square_split hp5 (ZMod.exists_sq_eq_neg_one_iff.mpr h3) _
  obtain ⟨y,z,hy⟩ := hl
  have hh : (((y^4+z^2-2248090 : ℤ) : ZMod (p^k)))=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by simpa using hy)
  refine ⟨y,z,?_⟩
  push_cast at hh ⊢
  linear_combination hh


end A266215Fiber



namespace A266215Descent
open scoped GaussianInt

private theorem norm_pow (a : GaussianInt) (k : ℕ) : (a^k).norm = a.norm^k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ,Zsqrtd.norm_mul,ih]

private theorem norm_dvd {a b : GaussianInt} (h : a ∣ b) : a.norm ∣ b.norm := by
  obtain ⟨c,rfl⟩ := h
  exact ⟨c.norm,Zsqrtd.norm_mul ..⟩

private theorem squarefree_quartic_core {s u v w : ℕ} (hs : Squarefree s)
    (hs0 : 0 < s) (hw : 0 < w) (hu : u ∣ s^2) (he : u*v^4 = s*w^4) : u=s := by
  have huv : 0 < u*v^4 := he ▸ by positivity
  have hu0 := Nat.pos_of_mul_pos_right huv
  have hv : v ≠ 0 := by intro h; simp [h] at huv
  apply Nat.eq_of_factorization_eq hu0.ne' hs0.ne'
  intro p
  have h1 := (Nat.factorization_le_iff_dvd hu0.ne' (pow_ne_zero _ hs0.ne')).2 hu p
  have h2 := congrArg (fun n : ℕ => n.factorization p) he
  simp only [Nat.factorization_mul hu0.ne' (pow_ne_zero _ hv),Nat.factorization_mul hs0.ne'
    (pow_ne_zero _ hw.ne'),Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h2
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h1
  have h3 := hs.natFactorization_le_one p
  omega

/-- A primitive Gaussian norm equal to a squarefree integer times a fourth
power has a representative in that same squarefree norm class. -/
private theorem gauss_descent {s w : ℕ} (hs : Squarefree s) (hs0 : 0<s) (hw : 0<w)
    (a : GaussianInt) (hc : IsRelPrime a (star a))
    (ha : a.norm = (s:ℤ)*(w:ℤ)^4) :
    ∃ d v : GaussianInt, a = d*v^4 ∧ d.norm = (s:ℤ) := by
  have he : a*star a=(s:GaussianInt)*(w:GaussianInt)^4 := by
    rw [←Zsqrtd.norm_eq_mul_conj,ha]; push_cast; rfl
  obtain ⟨d,e,⟨f,hf⟩,⟨g,hg⟩,hde⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (show (s:GaussianInt) ∣ a*star a from ⟨_,he⟩)
  have hc' : IsRelPrime f g := (hc.of_dvd_left ⟨d,by rw [hf,mul_comm]⟩).of_dvd_right
    ⟨e,by rw [hg,mul_comm]⟩
  have hfgo : f*g=(w:GaussianInt)^4 := by
    apply mul_left_cancel₀ (a:=(s:GaussianInt)) (by exact_mod_cast hs0.ne')
    calc
      _ = a*star a := by rw [hg,hf,hde]; ring
      _ = _ := he
  let : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid _
  obtain ⟨v,u,hu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr hc') hfgo
  let d' := d*(u:GaussianInt)
  have he' : a=d'*v^4 := by rw [hf,←hu]; dsimp [d']; ring
  refine ⟨d',v,he',?_⟩
  have hu' : (u:GaussianInt).norm=1 := (Zsqrtd.norm_eq_one_iff' (by decide) _).2 u.isUnit
  have hdvd : d'.norm ∣ (s:ℤ)^2 := by
    have hh := norm_dvd (show d ∣ (s:GaussianInt) from ⟨e,hde⟩)
    simpa [d',Zsqrtd.norm_mul,hu',pow_two] using hh
  have hfactor : d'.norm*v.norm^4=(s:ℤ)*(w:ℤ)^4 := by conv_rhs => rw [←ha,he',Zsqrtd.norm_mul,norm_pow]
  have hnn := GaussianInt.norm_nonneg d'
  have huN : d'.norm.natAbs ∣ s^2 := by simpa using Int.natAbs_dvd_natAbs.mpr hdvd
  have heN : d'.norm.natAbs*v.norm.natAbs^4 = s*w^4 := by
    simpa [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs hfactor
  have hh := squarefree_quartic_core hs hs0 hw huN heN
  omega


private theorem sf_odd : Squarefree (1124045 : ℕ) := by
  rw [show (1124045:ℕ) = 5*(13*17293) by decide,Nat.squarefree_mul (by decide),
    Nat.squarefree_mul (by decide)]
  exact ⟨(by norm_num : Nat.Prime 5).squarefree,(by norm_num : Nat.Prime 13).squarefree,
    (by norm_num : Nat.Prime 17293).squarefree⟩

private theorem sf_all : Squarefree (2248090 : ℕ) := by
  rw [show (2248090:ℕ)=2*1124045 by decide,Nat.squarefree_mul (by decide)]
  exact ⟨Nat.squarefree_two,sf_odd⟩

private theorem primitive_coords {Y Z W : ℕ} (hYW : Y.Coprime W)
    (he : Y^4+Z^2=2248090*W^4) : Y.Coprime Z := by
  apply Nat.coprime_of_dvd
  intro p hp hY hZ
  have hpW : p.Coprime W := hp.coprime_iff_not_dvd.mpr (fun h => hp.not_dvd_one
    (by simpa [hYW.gcd_eq_one] using Nat.dvd_gcd hY h))
  have hd : p^2 ∣ 2248090*W^4 := by
    rw [←he]
    exact dvd_add ((pow_dvd_pow_of_dvd hY 2).trans (pow_dvd_pow Y (by decide)))
      (pow_dvd_pow_of_dvd hZ 2)
  have hn := (hpW.pow_left 2 |>.pow_right 4).dvd_of_dvd_mul_right hd
  exact hp.not_isUnit (sf_all p (by simpa [pow_two] using hn))

private theorem parity_table : ∀ y z w : ZMod 8, y^4+z^2=2*w^4 →
    ¬(y.val%2=0 ∧ w.val%2=0) → y.val%2=1 ∧ z.val%2=1 ∧ w.val%2=1 := by decide

private theorem odd_coords {Y Z W : ℕ} (hYW : Y.Coprime W)
    (he : Y^4+Z^2=2248090*W^4) : Y%2=1 ∧ Z%2=1 ∧ W%2=1 := by
  have hc : ¬(2∣Y ∧ 2∣W) := by
    rintro ⟨h1,h2⟩
    exact Nat.prime_two.not_dvd_one (by simpa [hYW.gcd_eq_one] using Nat.dvd_gcd h1 h2)
  have hh := congrArg (fun n : ℕ => (n : ZMod 8)) he
  push_cast at hh
  have h2 : (2248090 : ZMod 8)=2 := by decide
  rw [h2] at hh
  have H := parity_table (Y:ZMod 8) (Z:ZMod 8) (W:ZMod 8) hh (by simpa [ZMod.val_natCast,Nat.dvd_iff_mod_eq_zero] using hc)
  simpa [ZMod.val_natCast] using H

private theorem divisor_four_odd {d n : ℤ} (h0 : 0 ≤ d) (hd : d ∣ 4) (hn : d ∣ n)
    (ho : n%2=1) : d=1 := by
  have hle := Int.le_of_dvd (by decide : (0:ℤ)<4) hd
  interval_cases d <;> omega

private theorem primitive_gauss {Y Z W : ℕ} (hYZ : Y.Coprime Z) (hOdd : W%2=1)
    (a : GaussianInt) (U V : ℤ)
    (huv : a=⟨U,V⟩) (hu : U-V=(Y:ℤ)^2) (hv : U+V=(Z:ℤ))
    (ha : a.norm=1124045*(W:ℤ)^4) : IsRelPrime a (star a) := by
  intro D hD hcD
  let I : GaussianInt := ⟨0,1⟩
  have hdU : D ∣ ((2*U : ℤ) : GaussianInt) := by
    convert dvd_add hD hcD using 1
    rw [huv]; ext <;> simp
    all_goals ring
  have hdV : D ∣ ((2*V : ℤ) : GaussianInt) := by
    have hh := dvd_mul_of_dvd_left (dvd_sub hD hcD) (-I)
    convert hh using 1
    rw [huv]; ext <;> simp [I,Zsqrtd.re_mul,Zsqrtd.im_mul]
    all_goals ring
  have hdY : D ∣ ((2*(Y:ℤ)^2 : ℤ) : GaussianInt) := by
    rw [←hu,mul_sub,Int.cast_sub]
    exact dvd_sub hdU hdV
  have hdZ : D ∣ ((2*(Z:ℤ) : ℤ) : GaussianInt) := by
    rw [←hv,mul_add,Int.cast_add]
    exact dvd_add hdU hdV
  obtain ⟨r,s,hrs⟩ := hYZ.isCoprime.pow_left (m:=2)
  have hd2 : D ∣ (2:GaussianInt) := by
    have hh : (r:GaussianInt)*(Y:GaussianInt)^2 + (s:GaussianInt)*(Z:GaussianInt) = 1 := by
      simpa using congrArg (fun z : ℤ => (z:GaussianInt)) hrs
    convert dvd_add (dvd_mul_of_dvd_left hdY (r:GaussianInt)) (dvd_mul_of_dvd_left hdZ (s:GaussianInt)) using 1
    push_cast
    linear_combination -2 * hh
  have hd4 : D.norm ∣ (4:ℤ) := by simpa [Zsqrtd.norm_def] using norm_dvd hd2
  have hdA : D.norm ∣ 1124045*(W:ℤ)^4 := ha ▸ norm_dvd hD
  have hwin : Odd (W:ℤ) := by exact_mod_cast Nat.odd_iff.mpr hOdd
  have ho : Odd (1124045*(W:ℤ)^4) := (by decide : Odd (1124045:ℤ)).mul (hwin.pow (n:=4))
  have hodd := Int.odd_iff.mp ho
  have hpos := GaussianInt.norm_nonneg D
  apply (Zsqrtd.norm_eq_one_iff' (by decide) D).1
  exact divisor_four_odd hpos hd4 hdA hodd


private def form {R : Type*} [CommRing R] (a b u v : R) : R :=
  a*(u^4-6*u^2*v^2+v^4)-4*b*u*v*(u^2-v^2)

private theorem gauss_form (a g : GaussianInt) :
    (a*g^4).re=form a.re a.im g.re g.im := by
  simp [form,pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]
  ring

private theorem residue_eight : ∀ a b u v : ZMod 8,
    form a b u v=1 → a=1 := by decide

private theorem residue_five : ∀ a b u v : ZMod 5,
    a^2+b^2=0 → (form a b u v=1 ∨ form a b u v=4) → a=1 ∨ a=4 := by decide

private theorem modulus_conditions {a g : GaussianInt} {Y : ℕ}
    (hn : a.norm=2248090) (hy : Y%2=1) (hy5 : ¬5∣Y) (he : (a*g^4).re=(Y:ℤ)^2) :
    a.re%40=1 ∨ a.re%40=9 := by
  have hh : a.re^2+a.im^2=2248090 := by
    rw [Zsqrtd.norm_def] at hn
    linear_combination hn
  rw [gauss_form] at he
  have h8 : ((Y:ZMod 8)^2)=1 := by
    have H : ∀ x : ZMod 8, x.val%2=1 → x^2=1 := by decide
    exact H _ (by simpa [ZMod.val_natCast] using hy)
  have he8 := congrArg (fun z : ℤ => (z:ZMod 8)) he
  simp only [form,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_ofNat,Int.cast_natCast,h8] at he8
  have ha8 := residue_eight _ _ _ _ he8
  have h5 : (Y:ZMod 5)^2=1 ∨ (Y:ZMod 5)^2=4 := by
    have H : ∀ x : ZMod 5, x≠0 → x^2=1 ∨ x^2=4 := by decide
    exact H _ (by simpa [ZMod.natCast_eq_zero_iff] using hy5)
  have he5 := congrArg (fun z : ℤ => (z:ZMod 5)) he
  have hn5 := congrArg (fun z : ℤ => (z:ZMod 5)) hh
  simp only [form,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_ofNat,Int.cast_natCast] at he5 hn5
  have hN5 : (2248090 : ZMod 5)=0 := by decide
  rw [hN5] at hn5
  have ha5 := residue_five _ _ _ _ hn5 (by rw [form,he5]; exact h5)
  have heq8 := (ZMod.intCast_eq_intCast_iff' a.re 1 8).1 (by simpa using ha8)
  rcases ha5 with h | h
  · have := (ZMod.intCast_eq_intCast_iff' a.re 1 5).1 (by simpa using h)
    omega
  · have := (ZMod.intCast_eq_intCast_iff' a.re 4 5).1 (by simpa using h)
    omega

private def rootBound (j : Fin 76) (high : Bool) : ℤ :=
  if high then ([0, 290, 447, 559, 650, 727, 795, 855, 910, 960, 1006, 1049, 1088, 1125, 1159, 1190, 1220, 1248, 1273, 1297, 1320, 1340, 1360, 1377, 1394, 1409, 1423, 1436, 1447, 1457, 1466, 1474, 1481, 1487, 1491, 1495, 1497, 1499, 1499, 1498, 1496, 1493, 1489, 1484, 1478, 1471, 1462, 1453, 1442, 1430, 1417, 1402, 1387, 1370, 1351, 1331, 1310, 1287, 1262, 1235, 1207, 1176, 1144, 1109, 1071, 1030, 986, 938, 886, 829, 765, 694, 611, 512, 385, 175] : List ℤ).getD j.val 0 else ([0, 246, 421, 539, 633, 712, 782, 844, 900, 951, 997, 1041, 1081, 1118, 1152, 1184, 1214, 1242, 1268, 1293, 1315, 1336, 1356, 1374, 1391, 1406, 1420, 1433, 1445, 1455, 1465, 1473, 1480, 1486, 1490, 1494, 1497, 1498, 1499, 1498, 1497, 1494, 1490, 1485, 1479, 1472, 1464, 1455, 1444, 1433, 1420, 1405, 1390, 1373, 1355, 1335, 1314, 1291, 1267, 1241, 1213, 1183, 1150, 1116, 1079, 1039, 995, 948, 897, 841, 779, 709, 629, 534, 414, 233] : List ℤ).getD j.val 0

private theorem norm_certificate : ∀ (j : Fin 76) (high : Bool),
    let a : ℤ := 40 * j.val - 1520 + (if high then 9 else 1)
    let d := 2248090 - a^2
    let r := rootBound j high
    d < 0 ∨ (0 ≤ r ∧ r^2<d ∧ d<(r+1)^2) := by decide

private theorem no_between_squares {b r : ℤ} (hr : 0 ≤ r) (hl : r^2<b^2) (hu : b^2<(r+1)^2) : False := by
  have hb : (0:ℤ) ≤ |b| := abs_nonneg _
  have hs : |b|^2=b^2 := sq_abs _
  have h1 : r < |b| := by
    by_contra! h
    have := sq_le_sq₀ hb hr |>.2 h
    omega
  have h2 : r+1 ≤ |b| := by omega
  have := sq_le_sq₀ (by omega : 0≤r+1) hb |>.2 h2
  omega

private theorem no_norm_choice (a : GaussianInt) (hn : a.norm=2248090)
    (hmod : a.re%40=1 ∨ a.re%40=9) : False := by
  have hh : a.re^2+a.im^2=2248090 := by
    rw [Zsqrtd.norm_def] at hn
    linear_combination hn
  have hab : -1500 < a.re ∧ a.re < 1500 := by
    constructor
    · by_contra! h
      nlinarith only [hh,sq_nonneg a.im,mul_nonneg_of_nonpos_of_nonpos (show a.re + 1500 ≤ 0 by omega) (show a.re - 1500 ≤ 0 by omega)]
    · by_contra! h
      nlinarith only [hh,sq_nonneg a.im,mul_nonneg (show 0 ≤ a.re - 1500 by omega) (show 0 ≤ a.re + 1500 by omega)]
  let j : Fin 76 := ⟨((a.re+1520)/40).toNat,by omega⟩
  have hj : (j.val : ℤ)=(a.re+1520)/40 := by dsimp [j]; omega
  have go (r : Bool) (he : a.re=40*j.val-1520+(if r then 9 else 1)) : False := by
    have H := norm_certificate j r
    simp only [←he] at H
    rcases H with h | ⟨h0,h1,h2⟩
    · nlinarith only [h,hh,sq_nonneg a.im]
    · apply no_between_squares (b:=a.im) h0 <;> linarith
  rcases hmod with h | h
  · apply go false; simp only [Bool.false_eq_true,↓reduceIte,hj]; omega
  · apply go true; simp only [↓reduceIte,hj]; omega


private theorem no_primitive_solution {Y Z W : ℕ} (hW : 0<W) (hYW : Y.Coprime W)
    (he : Y^4+Z^2=2248090*W^4) : False := by
  have hYZ := primitive_coords hYW he
  obtain ⟨hy,hz,hw⟩ := odd_coords hYW he
  have hy5 : ¬5∣Y := by
    intro hd
    have hz5 : 5∣Z := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have hh := congrArg (fun r : ℕ => (r:ZMod 5)) he
      push_cast at hh
      have hy0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
      rw [hy0,show (2248090 : ZMod 5)=0 by exact (ZMod.natCast_eq_zero_iff 2248090 5).2 (by decide)] at hh
      simp only [zero_pow (by decide : 4 ≠ 0),zero_add,zero_mul] at hh
      exact (ZMod.natCast_eq_zero_iff _ _).1 (by by_contra hn; exact pow_ne_zero 2 hn hh)
    exact (by decide : ¬5∣1) (by simpa [hYZ.gcd_eq_one] using Nat.dvd_gcd hd hz5)
  let U := ((Y:ℤ)^2+Z)/2
  let V := ((Z:ℤ)-(Y:ℤ)^2)/2
  let a : GaussianInt := ⟨U,V⟩
  have hy2 := Int.odd_iff.mp ((show Odd (Y:ℤ) by exact_mod_cast Nat.odd_iff.mpr hy).pow (n:=2))
  have hz2 : (Z:ℤ)%2=1 := by exact_mod_cast hz
  have hu : U-V=(Y:ℤ)^2 := by dsimp [U,V]; omega
  have hv : U+V=(Z:ℤ) := by dsimp [U,V]; omega
  have heZ : (Y:ℤ)^4+(Z:ℤ)^2=2248090*(W:ℤ)^4 := by exact_mod_cast he
  have ha : a.norm=1124045*(W:ℤ)^4 := by
    change U*U - (-1)*V*V = _
    rw [show (Y:ℤ)^4=((Y:ℤ)^2)^2 by ring,←hu,←hv] at heZ
    nlinarith only [heZ]
  have hc := primitive_gauss hYZ hw a U V rfl hu hv ha
  obtain ⟨d,g,hd,hn⟩ := gauss_descent (s:=1124045) sf_odd (by decide) hW a hc ha
  let c : GaussianInt := ⟨1,1⟩
  have hN : (c*d).norm=2248090 := by
    rw [Zsqrtd.norm_mul,hn]
    decide
  have hY : ((c*d)*g^4).re=(Y:ℤ)^2 := by
    rw [mul_assoc,←hd]
    simpa [c,a,Zsqrtd.re_mul,sub_eq_add_neg] using hu
  exact no_norm_choice _ hN (modulus_conditions hN hy hy5 hY)

/-- The fiber at 131 has no rational point. -/
theorem no_rational_131 : ¬∃ y z : ℚ, (131:ℚ)^3=y^4+z^2+1 := by
  rintro ⟨y,z,h⟩
  have he : y^4+z^2=(2248090:ℚ) := by norm_num at h; linarith
  have hz : z^2=((2248090:ℤ):ℚ)-y^4 := by push_cast; linear_combination he
  have hden := congrArg Rat.den hz
  rw [Rat.den_pow,Rat.intCast_sub_den,Rat.den_pow] at hden
  have hden' : z.den=y.den^2 := by
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    change z.den^2=(y.den^2)^2
    rw [←pow_mul]
    exact hden
  have hQ : (y.num:ℚ)^4+(z.num:ℚ)^2=2248090*(y.den:ℚ)^4 := by
    rw [←Rat.mul_den_eq_num,←Rat.mul_den_eq_num,hden']
    push_cast
    linear_combination (y.den:ℚ)^4 * he
  have hZ : y.num^4+z.num^2=2248090*(y.den:ℤ)^4 := by exact_mod_cast hQ
  apply no_primitive_solution y.den_pos y.reduced (Z:=z.num.natAbs)
  zify
  simpa only [Int.natCast_natAbs,Even.pow_abs (by decide : Even 4),sq_abs] using hZ

end A266215Descent

theorem A266215Fiber.rational_hasse_failure_131 :
    A266215Fiber.Everywhere 131 ∧
    (∃ y z : ℝ, 0<y ∧ 0<z ∧ (131:ℝ)^3=y^4+z^2+1) ∧
    ¬∃ y z : ℚ, (131:ℚ)^3=y^4+z^2+1 := by
  refine ⟨A266215Fiber.everywhere_131, ?_, A266215Descent.no_rational_131⟩
  exact ⟨1,Real.sqrt (131^3-2),by norm_num,Real.sqrt_pos.mpr (by norm_num),
    by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩
