import Mathlib
import FormalConjectures.Wikipedia.QuasiperfectNumbers
/-! Parity and the classical odd-square obstruction for quasiperfect numbers. -/
open scoped ArithmeticFunction.sigma
open ArithmeticFunction
namespace QuasiParity
theorem square_of_odd_sigma {n : ℕ} (hn : Odd n) (hs : Odd (σ 1 n)) : IsSquare n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    by_cases hk : k=0
    · simp [hk]
    have hpo := (Nat.odd_pow_iff hk).mp hn
    have hh : ∀ u : ℕ, (∑ i ∈ Finset.range u,p^i)%2=u%2 := by
      intro u
      induction u with
      | zero => simp
      | succ u ih =>
        rw [Finset.sum_range_succ,Nat.add_mod,ih,Nat.odd_iff.mp (show Odd (p^u) from hpo.pow)]
        omega
    rw [sigma_one_apply_prime_pow hp,Nat.odd_iff,hh] at hs
    have he : Even k := Nat.even_iff.mpr (by omega)
    obtain ⟨r,hr⟩ := he
    exact ⟨p^r,by rw [hr,pow_add]⟩
  | coprime a b ha hb hab ia ib =>
    rw [Nat.odd_mul] at hn
    rw [isMultiplicative_sigma.map_mul_of_coprime hab,Nat.odd_mul] at hs
    exact (ia hn.1 hs.1).mul (ib hn.2 hs.2)

private theorem prime_three_four : ∀ n : ℕ, n%4=3 → ∃ p, p.Prime ∧ p∣n ∧ p%4=3 := by
  apply induction_on_primes
  · simp
  · simp
  · intro p n hp ih h
    have small : ∀ a b : Fin 4, (a.val*b.val)%4=3 → a.val=3 ∨ b.val=3 := by decide
    have hh := small ⟨_,Nat.mod_lt p (by decide : 0<4)⟩ ⟨_,Nat.mod_lt n (by decide : 0<4)⟩ (by simpa only [←Nat.mul_mod] using h)
    rcases hh with hp4|hn4
    · exact ⟨p,hp,dvd_mul_right _ _,hp4⟩
    · obtain ⟨q,hq,hd,hq4⟩ := ih hn4
      exact ⟨q,hq,dvd_mul_of_dvd_right hd _,hq4⟩
theorem quasiperfect_odd_square {n : ℕ} (h : QuasiperfectNumbers.Quasiperfect n) :
    Odd n ∧ IsSquare n := by
  have hn : n≠0 := by rintro rfl; simpa [QuasiperfectNumbers.Quasiperfect] using h
  have hs : Odd (σ 1 n) := ⟨n,h⟩
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hcop : (2^k).Coprime m := hm.coprime_two_left.pow_left k
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop,Nat.odd_mul] at hs
  have sq := square_of_odd_sigma hm hs.2
  suffices hk : k=0 by simpa [hk] using (show Odd m ∧ IsSquare m from ⟨hm,sq⟩)
  by_contra hk
  let S := σ 1 (2^k)
  have gs : S+1=2^(k+1) := by
    dsimp [S]
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa using geom_sum_mul_add (1:ℕ) (k+1)
  have hqp := h
  rw [QuasiperfectNumbers.Quasiperfect,isMultiplicative_sigma.map_mul_of_coprime hcop] at hqp
  change S * σ 1 m=2*(2^k*m)+1 at hqp
  have hnew : S * σ 1 m = S*m+(m+1) := by
    rw [pow_succ] at gs
    nlinarith only [hqp,congrArg (fun z : ℕ => z*m) gs]
  have hd0 : S ∣ S*m+(m+1) := ⟨σ 1 m,hnew.symm⟩
  have dvdS : S ∣ m+1 := (Nat.dvd_add_right (show S ∣ S*m from Nat.dvd_mul_right S m)).mp hd0
  obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hS : S%4=3 := by
    rw [pow_succ,pow_succ] at gs
    omega
  obtain ⟨q,hq,hdq,hq4⟩ := prime_three_four S hS
  have hd := hdq.trans dvdS
  obtain ⟨w,hw⟩ := sq
  rw [hw] at hd
  have hz : (w:ZMod q)*(w:ZMod q)+1=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (w*w+1) q).mpr hd
  have sqneg : IsSquare (-1:ZMod q) := ⟨w,by linear_combination -hz⟩
  exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
    (Nat.mem_primeFactors.mpr ⟨hq,dvd_refl q,hq.ne_zero⟩) sqneg hq4

end QuasiParity
