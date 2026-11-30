import Mathlib

/-!
# Decimal digit sums of powers of six (OEIS A067864)

Credit: @vick33, Codex (GPT-6).
The existing Value-DD reduction (upstream PR 129074) isolates multipliers 1 through 7
and the restrictions from reduction modulo 9. These lemmas constrain its multiplier-7
case. They do not prove the conjecture that there are only finitely many members.

Write s(n) for the decimal digit sum. If s(6^k)=7k and k≥90000, then every exponent
from k through k+76 has digit sum greater than six times that exponent. Any member
there must also have multiplier seven and the difference of the exponents is divisible
by nine. If k≥1400000, at least one aligned 231-digit block of 6^k consists entirely
of nines. The bounds use the exact comparison 6^595<10^463 and a product inequality
for base-ten digit deficiency. No distributional or normality assumption is used.
-/

namespace A067864Progress
open Nat
abbrev s (n : ℕ) : ℕ := (Nat.digits 10 n).sum

theorem split (n : ℕ) : s n=n%10+s (n/10) := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · decide
  · unfold s
    rw [Nat.digits_eq_cons_digits_div (by norm_num) hn.ne',List.sum_cons]

theorem column (a b : ℕ) (hb : b<10) : s (10*a+b)=b+s a := by
  rw [split (10*a+b)]
  rw [show (10*a+b)/10=a by omega,show (10*a+b)%10=b by omega]

private theorem add_carry (a b c : ℕ) (hc : c≤1) : s (a+b+c) ≤ s a+s b+c := by
  by_cases h : a+b=0
  · have az : a=0 := by omega
    have bz : b=0 := by omega
    subst a; subst b
    interval_cases c <;> decide
  let t := (a%10+b%10+c)/10
  have t1 : t≤1 := by dsimp [t]; omega
  have q : (a+b+c)/10=a/10+b/10+t := by dsimp [t]; omega
  have ih := add_carry (a/10) (b/10) t t1
  have w := split (a+b+c)
  rw [q] at w
  have aeq := split a
  have beq := split b
  dsimp [t] at *
  omega
termination_by a+b
decreasing_by omega

private theorem subadd (a b : ℕ) : s (a+b) ≤ s a+s b := by simpa using add_carry a b 0 (by decide)

private theorem repeated (a n : ℕ) : s (a*n) ≤ s a*n := by
  induction n with
  | zero => simp [s]
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact (subadd _ _).trans (Nat.add_le_add_right ih _)

private theorem submul (a b : ℕ) : s (a*b) ≤ s a*s b := by
  by_cases z : b=0
  · subst b; simp [s]
  have ih := submul a (b/10)
  have ex : a*b=10*(a*(b/10))+a*(b%10) := by
    conv_lhs => rw [←Nat.div_add_mod b 10]
    ring
  calc s (a*b) = s (10*(a*(b/10))+a*(b%10)) := congrArg s ex
       _ ≤ s (10*(a*(b/10)))+s (a*(b%10)) := subadd _ _
       _ ≤ s a*(b%10)+s a*s (b/10) := by
         have sh := column (a*(b/10)) 0 (by decide)
         simp only [add_zero,zero_add] at sh
         rw [sh]
         have rep := repeated a (b%10)
         omega
       _ = s a*s b := by rw [← Nat.mul_add,← split]
termination_by b
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem complement (d a : ℕ) (ha : a<10^d) : s (10^d-1-a)+s a=9*d := by
  induction d generalizing a with
  | zero =>
    have : a=0 := by simpa using ha
    subst a; decide
  | succ d ih =>
    rw [pow_succ] at ha ⊢
    have hq : a/10<10^d := by omega
    have calc' : 10^d*10-1-a=10*(10^d-1-a/10)+(9-a%10) := by omega
    rw [calc',column _ _ (by omega)]
    have I := ih (a/10) hq
    have A := split a
    omega

private theorem pad_nines (d u : ℕ) : s (u*10^d+(10^d-1))=s u+9*d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,←Nat.mul_assoc]
    have pp : 0<10^d := by positivity
    have e : u*10^d*10+(10^d*10-1)=10*(u*10^d+(10^d-1))+9 := by omega
    rw [e,column _ _ (by decide),ih]
    omega

/-- A decimal integer close to the maximal digit sum keeps a large digit sum
after multiplication. The loss is controlled by the multiplier's digit sum. -/
theorem multiplication_defect (d a t : ℕ) (ha : a<10^d) (ht : 0<t) :
    9*d ≤ s (a*t) + s t*(9*d-s a) := by
  let c := 10^d-1-a
  have C : s c+s a=9*d := complement d a ha
  have id : (t-1)*10^d+(10^d-1)=(a*t+c*t)+(t-1) := by
    have ac : a+c+1=10^d := by dsimp [c]; omega
    have tt : t=(t-1)+1 := by omega
    have pp : 0<10^d := by positivity
    have tm := congrArg (fun u : ℕ => u*10^d) tt
    have am := congrArg (fun u : ℕ => u*t) ac
    have one : 10^d-1+1=10^d := by omega
    nlinarith only [tm,am,tt,one]
  have b := (subadd (a*t+c*t) (t-1)).trans
    (Nat.add_le_add_right ((subadd (a*t) (c*t)).trans (Nat.add_le_add_left (submul c t) _)) _)
  rw [←id,pad_nines] at b
  have eq : 9*d-s a=s c := by omega
  rw [eq,Nat.mul_comm (s t)]
  omega
end A067864Progress

namespace A067864Progress
open Nat
private abbrev sd (n : ℕ) : ℕ := (Nat.digits 10 n).sum
abbrev padded (k : ℕ) : ℕ := (463*k)/595+1

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 4000 in
theorem fits (k : ℕ) : 6^k<10^(padded k) := by
  have cert : (6:ℕ)^595 < 10^463 := by decide
  have upper := Nat.pow_le_pow_left cert.le k
  rw [←pow_mul,←pow_mul] at upper
  by_contra! h
  have lower := Nat.pow_le_pow_left h 595
  rw [←pow_mul,←pow_mul,mul_comm k 595] at lower
  have lt : 463*k<padded k*595 := by dsimp [padded]; omega
  have bad : (10:ℕ)^(463*k)<10^(padded k*595) := Nat.pow_lt_pow_right (by decide) lt
  omega

/-- If the ratio is seven, the deficiency of the padded decimal representation
from all nines grows by at most two per 595 exponents, up to rounding. -/
theorem deficit_bound (k : ℕ) (hk : sd (6^k)=7*k) :
    595*(9*padded k - sd (6^k)) ≤ 2*k+5355 := by rw [hk]; dsimp [padded]; omega

set_option maxHeartbeats 800000 in
private theorem small_multipliers (h : ℕ) (hh : h≤76) : sd (6^h)≤288 := by
  interval_cases h <;> decide

/-- A ratio-seven occurrence at a sufficiently large exponent forces a
76-exponent interval on which every digit sum is strictly larger than six
times its exponent. The intervening exponents need not be multiples of three. -/
theorem seven_ratio_window (k h : ℕ) (hk : 90000≤k) (hh : h≤76) (seven : sd (6^k)=7*k) :
    6*(k+h)<sd (6^(k+h)) := by
  have m := multiplication_defect (padded k) (6^k) (6^h) (fits k) (by positivity)
  change 9*padded k ≤ sd (6^k*6^h)+sd (6^h)*(9*padded k-sd (6^k)) at m
  rw [←pow_add,seven] at m
  have d := deficit_bound k seven
  rw [seven] at d
  have ub := Nat.mul_le_mul_right (9*padded k-7*k) (small_multipliers h hh)
  have lower : 7*k≤9*padded k := by dsimp [padded]; omega
  omega
end A067864Progress

namespace A067864Progress
open Nat

private theorem join_sum (u d r : ℕ) (hr : r<10^d) : s (u*10^d+r)=s u+s r := by
  induction d generalizing r with
  | zero =>
    have : r=0 := by simpa using hr
    subst r; simp [s]
  | succ d ih =>
    rw [pow_succ] at hr ⊢
    have rq : r/10<10^d := by omega
    have de : u*(10^d*10)+r=10*(u*10^d+r/10)+r%10 := by
      rw [←Nat.mul_assoc]; omega
    rw [de,column _ _ (by omega),ih _ rq]
    have eq := split r
    omega

private theorem positive_sum {n : ℕ} (hn : 0<n) : 0<s n := by
  have hh := Nat.getLast_digit_ne_zero 10 hn.ne'
  have mem := List.getLast_mem ((Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hn.ne')
  have le := List.le_sum_of_mem mem
  change 0<(Nat.digits 10 n).sum
  omega

private theorem missing_block {b r : ℕ} (h : r<10^b) (hn : r≠10^b-1) : s r+1≤9*b := by
  have c := complement b r h
  have p := positive_sum (show 0<10^b-1-r by omega)
  omega

private theorem no_block_bound (b t d n : ℕ) (ht : b*t≤d) (hn : n<10^d)
    (miss : ∀j<t, n/10^(b*j)%10^b≠10^b-1) : s n+t≤9*d := by
  induction t generalizing d n with
  | zero =>
    have h := complement d n hn
    omega
  | succ t ih =>
    have db : b≤d := by rw [Nat.mul_succ] at ht; omega
    have pe : 10^(d-b)*10^b=10^d := by rw [←pow_add,Nat.sub_add_cancel db]
    have q : n/10^b<10^(d-b) := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [pe])
    have rest (j : ℕ) (hj : j<t) : n/10^b/10^(b*j)%10^b≠10^b-1 := by
      rw [Nat.div_div_eq_div_mul,←pow_add]
      have tt := miss (j+1) (by omega)
      rwa [Nat.mul_succ,Nat.add_comm (b*j) b] at tt
    have ht' : b*t≤d-b := by rw [Nat.mul_succ] at ht; omega
    have hi := ih (d-b) (n/10^b) ht' q rest
    have hm := miss 0 (by omega)
    simp only [Nat.mul_zero,pow_zero,Nat.div_one] at hm
    have lo := Nat.mod_lt n (show 0<10^b by positivity)
    have ub := missing_block lo hm
    have es := join_sum (n/10^b) b (n%10^b) lo
    rw [Nat.mul_comm (n/10^b),Nat.div_add_mod] at es
    omega

/-- Above 1.4 million a ratio-seven exponent needs a block of at least 231
consecutive nines, even when only blocks aligned on multiples of 231
decimal positions are inspected (positions count from the units digit). -/
theorem seven_ratio_nines (k : ℕ) (hk : 1400000≤k) (seven : s (6^k)=7*k) :
    ∃ j<padded k/231, (6^k)/10^(231*j)%10^231=10^231-1 := by
  by_contra! h
  have ub := no_block_bound 231 (padded k/231) (padded k) (6^k) (Nat.mul_div_le _ _) (fits k) h
  rw [seven] at ub
  have db := deficit_bound k seven
  change 595*(9*padded k-s (6^k))≤2*k+5355 at db
  rw [seven] at db
  omega
private theorem nine_dvd (k : ℕ) (hk : 2≤k) : 9∣s (6^k) := by
  apply (Nat.nine_dvd_iff _).1
  obtain ⟨n,rfl⟩ : ∃n, k=n+2 := ⟨k-2,by omega⟩
  rw [pow_add]
  exact Dvd.dvd.mul_left (by decide : 9∣(6:ℕ)^2) _

/-- Modular filter used by the two exhaustive searches. -/
theorem admissible_multiple_three (k : ℕ) (hk : 2≤k) (mem : k∣s (6^k)) : 3∣k := by
  have cmp (a b : ℕ) (e : a<b) : a^k<b^k := Nat.pow_lt_pow_left e (by omega)
  have e1 := cmp 6 9 (by decide)
  have e2 := cmp 9 10 (by decide)
  have lim := missing_block (e1.trans e2) (show (6:ℕ)^k≠10^k-1 by omega)
  obtain ⟨j,hj⟩ := mem
  have h9 := nine_dvd k hk
  have pos := positive_sum (show 0<(6:ℕ)^k by positivity)
  rw [hj] at h9 pos lim
  have jp : 0<j := by
    by_contra! h
    have zz : j=0 := by omega
    rw [zz,Nat.mul_zero] at pos
    omega
  have ju : j<9 := by
    by_contra! h
    have le := Nat.mul_le_mul_left k h
    omega
  interval_cases j <;> omega

/-- Any other member in the following 76 exponents must have the same
multiplier seven, at an exponent displaced by a multiple of nine. -/
theorem seven_ratio_neighbours (k h : ℕ) (hk : 90000≤k) (hh : h≤76)
    (seven : s (6^k)=7*k) (mem : k+h∣s (6^(k+h))) :
    9∣h ∧ s (6^(k+h))=7*(k+h) := by
  let z := k+h
  have lo : 6*z<s (6^z) := seven_ratio_window k h hk hh seven
  have sz := complement (padded z) (6^z) (fits z)
  have top : 9*padded z<8*z := by dsimp [padded,z]; omega
  have ub : s (6^z)<8*z := by omega
  obtain ⟨j,J⟩ := mem
  change s (6^z)=z*j at J
  rw [J] at lo ub
  have eq : j=7 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with l|u
    · have h' := Nat.mul_le_mul_left z (show j≤6 by omega)
      omega
    · have h' := Nat.mul_le_mul_left z (show 8≤j by omega)
      omega
  rw [eq,Nat.mul_comm] at J
  have nx := nine_dvd k (by omega)
  have nz := nine_dvd z (by dsimp [z]; omega)
  rw [seven] at nx
  rw [J] at nz
  dsimp [z] at nz
  exact ⟨by omega,J⟩

end A067864Progress

namespace A067864Progress
open Nat

/-- For a multiple of 2^(i+m), a run of m decimal nines above i trailing
digits forces 2^m ≤ 5^i. The gap to the next multiple of 10^(i+m)
is a positive multiple of 2^(i+m), at most 10^i. -/
theorem nines_position {n i m : ℕ} (h2 : 2^(i+m)∣n)
    (block : n/10^i%10^m=10^m-1) : 2^m≤5^i := by
  let a := 10^i
  let b := 10^m
  let x := n/a
  let t := a-n%a
  have ap : 0<a := by dsimp [a]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  have lo : n%a<a := Nat.mod_lt _ ap
  have tp : 0<t := Nat.sub_pos_of_lt lo
  have up : t≤a := Nat.sub_le _ _
  have splitx : b*(x/b)+(b-1)=x := by
    have e := Nat.div_add_mod x b
    change x%b=b-1 at block
    rwa [block] at e
  have xx : x+1=b*(x/b+1) := by
    have eq : b-1+1=b := by omega
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have nt : n+t=10^(i+m)*(x/b+1) := by
    have v := Nat.div_add_mod n a
    change a*x+n%a=n at v
    have q : t+n%a=a := Nat.sub_add_cancel lo.le
    calc n+t = a*(x+1) := by rw [Nat.mul_succ]; omega
         _ = _ := by rw [xx,pow_add]; dsimp [a,b]; ring
  have dn : 2^(i+m)∣n+t := by
    rw [nt]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide : 2∣10) _) _
  have dt : 2^(i+m)∣t := (Nat.dvd_add_right h2).mp dn
  have sz := (Nat.le_of_dvd tp dt).trans up
  change 2^(i+m)≤10^i at sz
  rw [pow_add,show (10:ℕ)=2*5 by decide,mul_pow] at sz
  exact Nat.le_of_mul_le_mul_left sz (by positivity)

set_option exponentiation.threshold 300 in
theorem run231_starts_after_99 (k i : ℕ) (fitsPos : i+231≤k)
    (run : 6^k/10^i%10^231=10^231-1) : 100 ≤ i := by
  have d2 : 2^(i+231)∣6^k := (pow_dvd_pow 2 fitsPos).trans (pow_dvd_pow_of_dvd (by decide : 2∣6) k)
  have bd := nines_position d2 run
  have cert : (5:ℕ)^99<2^231 := by decide
  by_contra! h
  have le : (5:ℕ)^i≤5^99 := Nat.pow_le_pow_right (by decide) (by omega)
  omega
end A067864Progress
