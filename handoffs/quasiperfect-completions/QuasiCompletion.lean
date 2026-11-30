import Mathlib
import FormalConjectures.Wikipedia.QuasiperfectNumbers
open scoped ArithmeticFunction.sigma
open ArithmeticFunction
namespace QuasiCompletion
private theorem sigma_geom {p a : ℕ} (hp : p.Prime) :
    (σ 1 (p^a) : ℤ) * ((p:ℤ)-1) = (p:ℤ)^(a+1)-1 := by
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  exact geom_sum_mul _ _

theorem balance_iff {p a m : ℕ} (hp : p.Prime) (hm : m.Coprime p) :
    QuasiperfectNumbers.Quasiperfect (m*p^a) ↔
      (p:ℤ)^a * ((p:ℤ)*(σ 1 m)-2*m*(p-1)) = (σ 1 m : ℤ)+p-1 := by
  rw [QuasiperfectNumbers.Quasiperfect, isMultiplicative_sigma.map_mul_of_coprime (hm.pow_right a)]
  have hg := sigma_geom (a:=a) hp
  rw [pow_succ] at hg
  have ht :
      ((σ 1 m : ℤ)*(σ 1 (p^a):ℤ) - (2*(m:ℤ)*p^a+1))*((p:ℤ)-1) =
        (p:ℤ)^a*((p:ℤ)*(σ 1 m)-2*m*(p-1))-((σ 1 m:ℤ)+p-1) := by
    linear_combination (σ 1 m : ℤ) * hg
  have hp2 : 2 ≤ (p:ℤ) := by exact_mod_cast hp.two_le
  constructor
  · intro h
    have hh : (σ 1 m:ℤ)*(σ 1 (p^a):ℤ) = 2*((m:ℤ)*p^a)+1 := by exact_mod_cast h
    have hz : (σ 1 m:ℤ)*(σ 1 (p^a):ℤ) - (2*(m:ℤ)*p^a+1)=0 := by linarith
    rw [hz,zero_mul] at ht
    linarith
  · intro h
    have hz : ((σ 1 m:ℤ)*(σ 1 (p^a):ℤ) - (2*(m:ℤ)*p^a+1)) * ((p:ℤ)-1)=0 := by linarith
    have hzero := (mul_eq_zero.mp hz).resolve_right (by omega)
    have hh : (σ 1 m:ℤ)*(σ 1 (p^a):ℤ) = 2*((m:ℤ)*p^a)+1 := by linarith
    exact_mod_cast hh
/-- Removing the complete odd prime-power factor fixes its exponent from the
divisor sum of the remaining cofactor. -/
theorem exponent_eq {p a m : ℕ} (hp : p.Prime) (hp2 : 2<p) (hm : m.Coprime p)
    (h : QuasiperfectNumbers.Quasiperfect (m*p^a)) :
    a = (σ 1 m + p - 1).factorization p := by
  let D : ℤ := (p:ℤ)*(σ 1 m)-2*m*(p-1)
  have he : (p:ℤ)^a*D = (σ 1 m:ℤ)+p-1 := (balance_iff hp hm).1 h
  have hpz : (2:ℤ)<p := by exact_mod_cast hp2
  have hs : (0:ℤ) ≤ σ 1 m := by positivity
  have hD : 0 < D := by
    by_contra! hD
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (p:ℤ)^a by positivity) hD
    omega
  have hn : ¬p ∣ 2*m := by
    intro hd
    rcases hp.dvd_mul.mp hd with hd|hd
    · have := Nat.le_of_dvd (by decide : 0<2) hd; omega
    · exact (hp.coprime_iff_not_dvd.mp hm.symm) hd
  have hnd : ¬p ∣ D.toNat := by
    intro hd
    have hd' : (p:ℤ) ∣ (D.toNat:ℤ) := by exact_mod_cast hd
    rw [Int.toNat_of_nonneg hD.le] at hd'
    have ident : D = (p:ℤ)*((σ 1 m:ℤ)-2*m)+2*m := by dsimp [D]; ring
    rw [ident] at hd'
    have hh := (dvd_add_right (dvd_mul_right (p:ℤ) ((σ 1 m:ℤ)-2*m))).mp hd'
    exact hn (by exact_mod_cast hh)
  have hnat : p^a*D.toNat = σ 1 m + p - 1 := by
    have hh : (p:ℤ)^a*(D.toNat:ℤ) = ((σ 1 m + p - 1:ℕ):ℤ) := by
      rw [Int.toNat_of_nonneg hD.le,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
      exact he
    exact_mod_cast hh
  rw [← hnat,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by omega : D.toNat ≠ 0),
    Finsupp.add_apply,Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd hnd,add_zero]

theorem unique_exponent {p a b m : ℕ} (hp : p.Prime) (hp2 : 2<p) (hm : m.Coprime p)
    (ha : QuasiperfectNumbers.Quasiperfect (m*p^a))
    (hb : QuasiperfectNumbers.Quasiperfect (m*p^b)) : a=b :=
  (exponent_eq hp hp2 hm ha).trans (exponent_eq hp hp2 hm hb).symm

/-- Proper unitary cofactors of a quasiperfect number are deficient. -/
theorem deficient_of_completion {m n : ℕ} (hmn : m.Coprime n) (hn : 1<n)
    (h : QuasiperfectNumbers.Quasiperfect (m*n)) : σ 1 m < 2*m := by
  rw [QuasiperfectNumbers.Quasiperfect,isMultiplicative_sigma.map_mul_of_coprime hmn] at h
  have hn0 : n ≠ 0 := by omega
  have hsum : n+1 ≤ σ 1 n := by
    rw [sigma_one_apply]
    have hs : ({1,n}:Finset ℕ) ⊆ n.divisors := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> simp [hn0]
    have := Finset.sum_le_sum_of_subset_of_nonneg hs (f:=id) (by intros; exact Nat.zero_le _)
    simpa [show 1≠n by omega,add_comm] using this
  have hm0 : m ≠ 0 := by rintro rfl; simp at h
  by_contra! hbad
  have hi := Nat.mul_le_mul hbad hsum
  have hmpos := Nat.pos_of_ne_zero hm0
  nlinarith

theorem two_prime_balance {m p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hm : m.Coprime p) (hr : (m*p^a).Coprime q)
    (h : QuasiperfectNumbers.Quasiperfect ((m*p^a)*q^b)) :
    let s : ℤ := σ 1 m
    let X : ℤ := (p:ℤ)^a
    let Y : ℤ := (q:ℤ)^b
    s*((p:ℤ)*X-1)*(q*Y-1) = (2*m*X*Y+1)*(p-1)*(q-1) := by
  dsimp only
  rw [QuasiperfectNumbers.Quasiperfect,isMultiplicative_sigma.map_mul_of_coprime (hr.pow_right b),
    isMultiplicative_sigma.map_mul_of_coprime (hm.pow_right a)] at h
  have he : (σ 1 m:ℤ)*(σ 1 (p^a):ℤ)*(σ 1 (q^b):ℤ) =
    2*((m:ℤ)*p^a*q^b)+1 := by exact_mod_cast h
  have hg := sigma_geom (a:=a) hp
  have hh := sigma_geom (a:=b) hq
  rw [pow_succ] at hg hh
  calc
    _ = (σ 1 m:ℤ)*((σ 1 (p^a):ℤ)*((p:ℤ)-1))*((σ 1 (q^b):ℤ)*((q:ℤ)-1)) := by
      rw [hg,hh];ring
    _ = (2*((m:ℤ)*p^a*q^b)+1)*(p-1)*(q-1) := by rw [←he];ring
    _ = _ := by ring

/-- Two remaining prime powers become a positive divisor pair of an explicit integer. -/
theorem divisor_pair {m s p q X Y : ℤ}
    (h : s*(p*X-1)*(q*Y-1) = (2*m*X*Y+1)*(p-1)*(q-1)) :
    let delta := (p-1)*(q-1)
    let A := s*p*q-2*m*delta
    (A*X-s*q)*(A*Y-s*p) = delta*(A+2*m*s) := by
  dsimp only
  linear_combination (s*p*q-2*m*((p-1)*(q-1)))*h

/-- Each unitary prime-power component is smaller than four times its cofactor. -/
theorem one_tail_bounds {m p a : ℕ} (hp : p.Prime) (hm : m.Coprime p)
    (hx : 1<p^a) (h : QuasiperfectNumbers.Quasiperfect (m*p^a)) :
    p < 2*m ∧ p^a < 4*m := by
  have hs := deficient_of_completion (hm.pow_right a) hx h
  have he := (balance_iff hp hm).1 h
  let D : ℤ := (p:ℤ)*(σ 1 m)-2*m*(p-1)
  change (p:ℤ)^a*D = (σ 1 m:ℤ)+p-1 at he
  have hs0 : 0 ≤ (σ 1 m:ℤ) := by positivity
  have hp2 : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hs' : (σ 1 m:ℤ)<2*m := by exact_mod_cast hs
  have X : 0 < (p:ℤ)^a := by positivity
  have hD : 0<D := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos X.le hh
    omega
  have hdpos : 1 ≤ D := by omega
  have hgap : (p:ℤ) ≤ (2*m-(σ 1 m:ℤ))*p := by
    calc
      _ = 1*(p:ℤ) := by ring
      _ ≤ _ := by gcongr;omega
  have hpM : (p:ℤ)<2*m := by dsimp [D] at hD; nlinarith
  have hb : (p:ℤ)^a ≤ (p:ℤ)^a*D := by simpa using mul_le_mul_of_nonneg_left hdpos X.le
  constructor
  · exact_mod_cast hpM
  · have hh : (p:ℤ)^a < 4*m := by linarith
    exact_mod_cast hh

/-- The two factors in the divisor-pair identity are positive for an actual completion. -/
theorem two_tail_positive {m s p q X Y : ℤ}
    (hs : 1 ≤ s) (hp : 2 ≤ p) (hq : 2 ≤ q) (hx : 1 ≤ X) (hy : 1 ≤ Y)
    (h : s*(p*X-1)*(q*Y-1) = (2*m*X*Y+1)*(p-1)*(q-1)) :
    let A := s*p*q-2*m*((p-1)*(q-1))
    0<A ∧ 0<A*X-s*q ∧ 0<A*Y-s*p := by
  let A := s*p*q-2*m*((p-1)*(q-1))
  have hd : 0<(p-1)*(q-1) := mul_pos (by omega) (by omega)
  have ex : Y*(A*X-s*q)=s*(p*X-1)+(p-1)*(q-1) := by
    dsimp [A];linear_combination h
  have ey : X*(A*Y-s*p)=s*(q*Y-1)+(p-1)*(q-1) := by
    dsimp [A];linear_combination h
  have hpx : 1 ≤ p*X := by calc
    _ = (1:ℤ)*1 := by norm_num
    _ ≤ _ := by gcongr <;> omega
  have hqy : 1 ≤ q*Y := by calc
    _ = (1:ℤ)*1 := by norm_num
    _ ≤ _ := by gcongr <;> omega
  have hposU : 0<A*X-s*q := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0≤Y) hh
    have := mul_nonneg (by omega : 0 ≤ s) (sub_nonneg.mpr hpx)
    omega
  have hposV : 0<A*Y-s*p := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0≤X) hh
    have := mul_nonneg (by omega : 0 ≤ s) (sub_nonneg.mpr hqy)
    omega
  refine ⟨?_,hposU,hposV⟩
  change 0<A
  by_contra! hh
  have := mul_nonpos_of_nonpos_of_nonneg hh (by omega : 0≤X)
  have := mul_nonneg (by omega : 0 ≤ s) (by omega : 0≤q)
  omega

/-- A numerical bound obtained by using both factors of the same integer. -/
theorem product_bound {m s p q X Y : ℤ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hx : 1 ≤ X) (hy : 1 ≤ Y)
    (h : s*(p*X-1)*(q*Y-1) = (2*m*X*Y+1)*(p-1)*(q-1)) :
    X*Y ≤ (p-1)*(q-1)*(1+2*m*s)*(1+s*p+s*q)+(s*p)*(s*q) := by
  let d := (p-1)*(q-1)
  let A := s*p*q-2*m*d
  let U := A*X-s*q
  let V := A*Y-s*p
  have hh := two_tail_positive hs hp hq hx hy h
  change 0<A ∧ 0<U ∧ 0<V at hh
  rcases hh with ⟨hposA,hposU,hposV⟩
  have hp0 : 0 ≤ s*p := mul_nonneg (by omega) (by omega)
  have hq0 : 0 ≤ s*q := mul_nonneg (by omega) (by omega)
  have hD : 0 ≤ d := mul_nonneg (by omega) (by omega)
  have H := divisor_pair h
  change U*V = d*(A+2*m*s) at H
  have hu : U ≤ U*V := by
    calc U = U*1 := by ring
         _ ≤ _ := by gcongr <;> omega
  have hv : V ≤ U*V := by
    calc V = 1*V := by ring
         _ ≤ _ := by gcongr <;> omega
  have ha : 1 ≤ A := by omega
  have ha2 : A ≤ A^2 := by nlinarith [mul_nonneg (by omega : 0 ≤ A) (by omega : 0 ≤ A-1)]
  have hs2 : 0 ≤ 2*m*s := by positivity
  have haz : 0 ≤ 1+s*p+s*q := by omega
  have hBC : 0 ≤ (s*p)*(s*q) := mul_nonneg hp0 hq0
  have hA2 : 1 ≤ A^2 := by omega
  have hK : d*(A+2*m*s) ≤ A^2*(d*(1+2*m*s)) := by
    have Hs := mul_le_mul_of_nonneg_right hA2 hs2
    have hk : A+2*m*s ≤ A^2*(1+2*m*s) := by nlinarith only [ha2,Hs]
    nlinarith only [mul_le_mul_of_nonneg_left hk hD]
  have hUV : A^2*(X*Y) = U*V+(s*p)*U+(s*q)*V+(s*p)*(s*q) := by
    dsimp [U,V]; ring
  have h1 := mul_le_mul_of_nonneg_left hu hp0
  have h2 := mul_le_mul_of_nonneg_left hv hq0
  have h3 := mul_le_mul_of_nonneg_right hK haz
  have h4 := mul_le_mul_of_nonneg_right hA2 hBC
  have small : A^2*(X*Y) ≤ U*V*(1+s*p+s*q)+(s*p)*(s*q) := by
    nlinarith only [h1,h2,hUV]
  rw [H] at small
  have hmain : A^2*(X*Y) ≤ A^2*(d*(1+2*m*s)*(1+s*p+s*q)+(s*p)*(s*q)) := by
    nlinarith only [small,h3,h4]
  exact (mul_le_mul_iff_right₀ (by omega : 0<A^2)).mp hmain

theorem bounded_smallest_base {m s p q : ℤ} (hm : 1 ≤ m) (hs : s<2*m)
    (hp : 2 ≤ p) (hpq : p≤q) (hA : 0<s*p*q-2*m*((p-1)*(q-1))) : p<4*m := by
  by_contra! hh
  have hq : 0 ≤ q := by omega
  have h1 := mul_le_mul_of_nonneg_right hh hq
  have h2 := mul_le_mul_of_nonneg_right (by omega : s≤2*m-1) (mul_nonneg (by omega : 0≤p) hq)
  have h3 := mul_le_mul_of_nonneg_left hpq (by omega : 0 ≤ m)
  nlinarith only [hA,h1,h2,h3,hm]

theorem numerical_small_core {m s p q X Y : ℤ} (hm : 1 ≤ m) (hs : 1 ≤ s) (hsm : s<2*m)
    (hp : 2 ≤ p) (hpq : p ≤ q) (hx : 1 ≤ X) (hy : 1 ≤ Y)
    (hlim : p*s < 2*m*(p-1))
    (h : s*(p*X-1)*(q*Y-1) = (2*m*X*Y+1)*(p-1)*(q-1)) :
    m*X*Y ≤ 4128*m^9 := by
  have hq : 2 ≤ q := by omega
  have hA := (two_tail_positive hs hp hq hx hy h).1
  have hpB := bounded_smallest_base hm hsm hp hpq hA
  have hq1 : q < 2*m*(p-1) := by
    have hc : p*s-2*m*(p-1) ≤ -1 := by omega
    have hmul := mul_le_mul_of_nonneg_right hc (by omega : 0≤q)
    nlinarith only [hmul,hA]
  have hqB : q ≤ 8*m^2 := by
    have hh := mul_le_mul_of_nonneg_left hpB.le (by omega : 0 ≤ m)
    nlinarith only [hq1,hh,hm]
  have hδ : (p-1)*(q-1) ≤ 32*m^3 := by
    calc
      _ ≤ (4*m)*(8*m^2) := by gcongr <;> omega
      _ = _ := by ring
  have hB : s*p ≤ 8*m^2 := by
    calc
      _ ≤ (2*m)*(4*m) := by gcongr <;> omega
      _ = _ := by ring
  have hC : s*q ≤ 16*m^3 := by
    calc
      _ ≤ (2*m)*(8*m^2) := by gcongr <;> omega
      _ = _ := by ring
  have hm2 : 1 ≤ m^2 := by nlinarith [sq_nonneg (m-1)]
  have hms : 1+2*m*s ≤ 5*m^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsm.le (by omega : 0 ≤ m)]
  have h23 : m^2 ≤ m^3 := pow_le_pow_right₀ hm (by decide)
  have hbc : 1+s*p+s*q ≤ 25*m^3 := by omega
  have hmul : (s*p)*(s*q) ≤ 128*m^5 := by
    calc
      _ ≤ (8*m^2)*(16*m^3) := by gcongr
      _ = _ := by ring
  have hfirst : (p-1)*(q-1)*(1+2*m*s)*(1+s*p+s*q) ≤ 4000*m^8 := by
    calc
      _ ≤ 32*m^3*(5*m^2)*(25*m^3) := by gcongr
      _ = _ := by ring
  have h58 : m^5 ≤ m^8 := pow_le_pow_right₀ hm (by decide)
  have prod := product_bound hm hs hp hq hx hy h
  have hxy : X*Y ≤ 4128*m^8 := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hxy (by omega : 0 ≤ m)]

/-- Every quasiperfect completion of a fixed cofactor by two distinct odd
prime powers lies below an explicit polynomial in that cofactor. -/
theorem quasiperfect_two_tail_bound {m p q a b : ℕ} (hm1 : 0 < m)
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2<p) (hpq : p≤q)
    (ha : 0<a) (hb : 0<b) (hm : m.Coprime p) (hr : (m*p^a).Coprime q)
    (h : QuasiperfectNumbers.Quasiperfect ((m*p^a)*q^b)) :
    m*p^a*q^b ≤ 4128*m^9 := by
  let s : ℤ := σ 1 m
  let X : ℤ := (p:ℤ)^a
  let Y : ℤ := (q:ℤ)^b
  have hx : 1<p^a := one_lt_pow₀ hp.one_lt (by omega)
  have hy : 1<q^b := one_lt_pow₀ hq.one_lt (by omega)
  have hxc : (1:ℤ)<X := by dsimp [X]; exact_mod_cast hx
  have hyc : (1:ℤ)<Y := by dsimp [Y]; exact_mod_cast hy
  have hmq := (Nat.coprime_mul_iff_left.mp hr).1
  have htail : 1<p^a*q^b := by nlinarith
  have hc : m.Coprime (p^a*q^b) := (hm.pow_right a).mul_right (hmq.pow_right b)
  have hs0 := deficient_of_completion hc htail (by simpa only [Nat.mul_assoc] using h)
  have hsm : s<2*m := by dsimp [s];exact_mod_cast hs0
  have hmz : 1 ≤ (m:ℤ) := by exact_mod_cast hm1
  have hsz : 1 ≤ s := by dsimp [s];exact_mod_cast (sigma_pos_iff.mpr hm1 : 0<σ 1 m)
  have hpz : (2:ℤ)<p := by exact_mod_cast hp2
  have hpqz : (p:ℤ)≤q := by exact_mod_cast hpq
  have he := two_prime_balance hp hq hm hr h
  change s*((p:ℤ)*X-1)*(q*Y-1) = (2*m*X*Y+1)*(p-1)*(q-1) at he
  suffices hh : (m:ℤ)*X*Y ≤ 4128*m^9 by
    dsimp [X,Y] at hh
    exact_mod_cast hh
  by_cases hlim : (p:ℤ)*s < 2*m*(p-1)
  · exact numerical_small_core hmz hsz hsm hpz.le hpqz hxc.le hyc.le hlim he
  · have hne : (p:ℤ)*s ≠ 2*m*(p-1) := by
      intro eq
      have hd : (p:ℤ) ∣ 2*m := ⟨2*m-s,by nlinarith only [eq]⟩
      have hd' : p ∣ 2*m := by exact_mod_cast hd
      rcases hp.dvd_mul.mp hd' with hd'|hd'
      · have := Nat.le_of_dvd (by decide : 0<2) hd';omega
      · exact hp.coprime_iff_not_dvd.mp hm.symm hd'
    have hA : 1 ≤ (p:ℤ)*s-2*m*(p-1) := by omega
    have hh := deficient_of_completion (hr.pow_right b) hy h
    rw [isMultiplicative_sigma.map_mul_of_coprime (hm.pow_right a)] at hh
    have hdef : s*(σ 1 (p^a):ℤ)<2*m*X := by dsimp [s,X];exact_mod_cast (by simpa [Nat.mul_assoc] using hh : σ 1 m * σ 1 (p^a)<2*m*p^a)
    have hg := sigma_geom (a:=a) hp
    rw [pow_succ] at hg
    change (σ 1 (p^a):ℤ)*((p:ℤ)-1)=X*p-1 at hg
    have strong : s*(p*X-1)<2*m*X*(p-1) := by
      calc
        _ = s*((σ 1 (p^a):ℤ)*((p:ℤ)-1)) := by rw [hg];ring
        _ = (s*(σ 1 (p^a):ℤ))*((p:ℤ)-1) := by ring
        _ < _ := mul_lt_mul_of_pos_right hdef (by omega)
    have hxB : X<2*m := by
      have hmul := mul_le_mul_of_nonneg_left hA (by omega : 0 ≤ X)
      nlinarith only [hmul,strong,hsm]
    have hyB := (one_tail_bounds hq hr hy h).2
    have hyZ : Y<4*((m:ℤ)*X) := by dsimp [X,Y];exact_mod_cast hyB
    have hm49 : (m:ℤ)^4 ≤ m^9 := pow_le_pow_right₀ hmz (by decide)
    have hyy : Y ≤ 8*(m:ℤ)^2 := by
      have := mul_le_mul_of_nonneg_left hxB.le (by omega : (0:ℤ) ≤ m)
      nlinarith
    calc
      _ ≤ (m:ℤ)*(2*m)*(8*m^2) := by gcongr <;> omega
      _ = 16*(m:ℤ)^4 := by ring
      _ ≤ _ := by nlinarith only [hm49,show (0:ℤ) ≤ (m:ℤ)^9 by positivity]

end QuasiCompletion
