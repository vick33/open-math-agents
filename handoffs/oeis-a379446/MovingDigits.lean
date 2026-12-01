import Mathlib
namespace PowerDigitWindow

private def binomTail (x : ℕ) :=
  45+x*(120+x*(210+x*(252+x*(210+x*(120+x*(45+x*(10+x)))))))
def q : ℕ → ℕ
  | 0 => 1
  | n+1 => 5*q n + 2^(n+1)*(q n)^2*binomTail (2^(n+2)*q n)

theorem power_exact (n : ℕ) : 5^(10^n) = 2^(n+2)*q n+1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ 10, pow_mul,ih]
    simp only [q,binomTail, pow_succ' 2]
    ring

theorem q_odd (n : ℕ) : q n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [q,pow_succ',Nat.add_mod,Nat.mul_mod,ih]

theorem q_three {n : ℕ} (h : 0<n) : q n % 4=3 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  induction m with
  | zero => decide
  | succ m ih =>
    change (5*q (m+1)+2^(m+2)*q (m+1)^2*binomTail _)%4=3
    rw [show (2:ℕ)^(m+2)=4*2^m by ring]
    simp [Nat.add_mod,Nat.mul_mod,ih]

theorem shift_grows (n : ℕ) :
    ∃ a : ℕ, Odd a ∧ q (n+1) = 5*q n + 2^(n+1)*a := by
  refine ⟨q n^2*binomTail (2^(n+2)*q n),?_,by simp [q,Nat.mul_assoc]⟩
  apply Nat.odd_iff.mpr
  simp [binomTail,Nat.mul_mod,Nat.add_mod,pow_succ',q_odd]

theorem stable_step (k b : ℕ) (hb : k ≤ b+1) (j : ℕ) :
    q (b+j) ≡ 5^j*q b [MOD 2^k] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    obtain ⟨a,_,ha⟩ := shift_grows (b+j)
    rw [show b+(j+1)=b+j+1 by omega, ha]
    have zero : 2^(b+j+1)*a ≡ 0 [MOD 2^k] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (by omega)) _)
    have h := (ih.mul_left 5).add zero
    simpa [pow_succ',Nat.mul_assoc] using h

def word (k n : ℕ) := q n / 4 % 2^k

theorem residue_collision (k b : ℕ) (hb : k+1≤b) (i j : ℕ) :
    q (b+i) ≡ q (b+j) [MOD 2^(k+2)] ↔ i ≡ j [MOD 2^k] := by
  let M:=2^(k+2)
  have hr := stable_step (k+2) b (by omega) i
  have hs := stable_step (k+2) b (by omega) j
  have cop : Nat.Coprime (2^(k+2)) (q b) := by
    apply Nat.Coprime.pow_left
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro d
    have := Nat.mod_eq_zero_of_dvd d
    rw [q_odd] at this
    contradiction
  have ident : (5:ZMod M)^orderOf (5:ZMod M)=1 := pow_orderOf_eq_one _
  have ofo : IsOfFinOrder (5:ZMod M) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨2^k, by positivity, by simpa [M,ZMod.orderOf_five] using ident⟩
  have iff' : 5^i ≡ 5^j [MOD 2^(k+2)] ↔ i ≡ j [MOD 2^k] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    simpa [M,ZMod.orderOf_five] using (ofo.pow_eq_pow_iff_modEq (n:=i) (m:=j))
  constructor
  · intro h
    exact iff'.mp (Nat.ModEq.cancel_right_of_coprime cop (hr.symm.trans (h.trans hs)))
  · intro h; exact hr.trans (((iff'.mpr h).mul_right (q b)).trans hs.symm)

theorem words_collision (k b : ℕ) (hb : k+1≤b) (i j : ℕ) :
    word k (b+i) = word k (b+j) ↔ i ≡ j [MOD 2^k] := by
  have Q (m : ℕ) (hm : 0 < m) : q m = 4*(q m/4)+3 := by
    have eq:=Nat.mod_add_div (q m) 4
    rw [q_three hm] at eq
    omega
  have M : (2:ℕ)^(k+2)=4*2^k := by ring
  rw [←residue_collision k b hb i j]
  have qa:=Q (b+i) (by omega)
  have qb:=Q (b+j) (by omega)
  constructor
  · intro h
    rw [qa,qb,M]
    exact ((show (q (b+i)/4) ≡ (q (b+j)/4) [MOD 2^k] from h).mul_left' 4).add_right 3
  · intro h
    rw [qa,qb,M] at h
    exact Nat.ModEq.mul_left_cancel' (by decide : 4≠0) (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 3) h)

theorem every_word_once (k b : ℕ) (hb : k+1≤b) (w : Fin (2^k)) :
    ∃! j : Fin (2^k), word k (b+j.val) = w.val := by
  let F : Fin (2^k) → Fin (2^k) := fun j => ⟨word k (b+j.val),Nat.mod_lt _ (by positivity)⟩
  have inj : Function.Injective F := by
    intro i j h
    have he := (words_collision k b hb i.val j.val).mp (congrArg Fin.val h)
    apply Fin.ext
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using he
  obtain ⟨j,hj⟩ := (Finite.injective_iff_surjective.mp inj) w
  exact ⟨j,congrArg Fin.val hj,fun i hi => inj (by exact (Fin.ext hi).trans hj.symm)⟩

/-- Extract the observed k bits directly from the integer in the OEIS statement. -/
def observed (k n : ℕ) := 10^(10^n) / 2^(10^n+n+4) % 2^k

theorem observed_eq_word (k n : ℕ) : observed k n = word k n := by
  have P : 10^(10^n) = 2^(10^n)*(2^(n+2)*q n+1) := by
    rw [←power_exact,←mul_pow];rfl
  unfold observed word
  rw [P,show 10^n+n+4=10^n+((n+2)+2) by omega,pow_add 2 (10^n) ((n+2)+2), ←Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left _ (by positivity),pow_add 2 (n+2) 2,←Nat.div_div_eq_div_mul]
  have lt : 1<(2:ℕ)^(n+2) := Nat.one_lt_pow (by omega) (by decide)
  rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt lt]
  simp

theorem every_observed_word_once (k b : ℕ) (hb : k+1 ≤ b) (w : Fin (2^k)) :
    ∃! j : Fin (2^k), observed k (b+j.val) = w.val := by
  simpa only [observed_eq_word] using every_word_once k b hb w

theorem popcount_shift (n : ℕ) :
    (Nat.digits 2 (10^(10^n))).count 1 = (Nat.digits 2 (5^(10^n))).count 1 := by
  have P : 10^(10^n) = 2^(10^n)*5^(10^n) := by rw [←mul_pow];rfl
  rw [P,Nat.digits_base_pow_mul (k:=10^n) (by decide : 1<2) (by positivity : 0<5^(10^n))]
  simp [List.count_eq_zero]

#print axioms power_exact
#print axioms every_observed_word_once
#print axioms popcount_shift
end PowerDigitWindow

