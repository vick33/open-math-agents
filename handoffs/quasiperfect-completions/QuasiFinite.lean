import QuasiCompletion
import QuasiParity
/-! An effective search for two-prime-power completions of any fixed cofactor. -/
open scoped ArithmeticFunction.sigma
open ArithmeticFunction
namespace QuasiFinite

theorem decompose {n : ℕ} (h : QuasiperfectNumbers.Quasiperfect n) :
    ∃ m p q a b : ℕ, 0 < m ∧ p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ 0 < a ∧ 0 < b ∧
      m.Coprime p ∧ (m*p^a).Coprime q ∧ n=m*p^a*q^b := by
  have hn : n≠0 := by rintro rfl; simpa [QuasiperfectNumbers.Quasiperfect] using h
  have hn1 : n≠1 := by rintro rfl; simpa [QuasiperfectNumbers.Quasiperfect] using h
  let p:=n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  have hpn : p∣n := Nat.minFac_dvd n
  have oddn := (QuasiParity.quasiperfect_odd_square h).1
  have hp2 : 2 < p := by
    have := hp.two_le
    by_contra! hh
    have h2 : p=2 := by omega
    rw [h2] at hpn
    exact (Nat.not_even_iff_odd.mpr oddn) (even_iff_two_dvd.mpr hpn)
  obtain ⟨a,u,hpu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have ha : 0 < a := by
    by_contra! hh
    have : a=0 := by omega
    simp [this] at he
    exact hpu (he ▸ hpn)
  have hu : u≠0 := by rintro rfl; simp [hn] at he
  have hu1 : u≠1 := by
    rintro rfl
    simp at he
    have hpp : QuasiperfectNumbers.Quasiperfect (1*p^a) := by simpa [←he] using h
    have tail := QuasiCompletion.one_tail_bounds hp (by simp : (1:ℕ).Coprime p) (one_lt_pow₀ hp.one_lt (by omega)) hpp
    omega
  let q:=u.minFac
  have hq : q.Prime := Nat.minFac_prime hu1
  have hqu : q∣u := Nat.minFac_dvd u
  have hpq : p < q := by
    have hqn : q∣n := he ▸ dvd_mul_of_dvd_right hqu _
    have hl : p≤q := Nat.minFac_le_of_dvd hq.two_le hqn
    exact lt_of_le_of_ne hl (fun eq => hpu (eq ▸ hqu))
  obtain ⟨b,m,hmq,he2⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu q hq.ne_one
  have hb : 0 < b := by
    by_contra! hh
    have : b=0 := by omega
    simp [this] at he2
    exact hmq (he2 ▸ hqu)
  have hm : 0 < m := by
    by_contra! hh
    have hz : m=0 := by omega
    simp [hz,hu] at he2
  have hmp : m.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun hd => hpu (he2 ▸ dvd_mul_of_dvd_right hd _))).symm
  have hqp : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hsc : (m*p^a).Coprime q := (Nat.coprime_mul_iff_left).mpr ⟨(hq.coprime_iff_not_dvd.mpr hmq).symm,hqp.pow_left a⟩
  exact ⟨m,p,q,a,b,hm,hp,hq,hp2,hpq,ha,hb,hmp,hsc,by rw [he,he2];ring⟩
/-- Finite exact search space for a prescribed unitary cofactor. -/
noncomputable def candidates (m : ℕ) : Finset ℕ :=
  (Finset.range (4128*m^9+1)).filter fun n =>
    m ∣ n ∧ m.Coprime (n/m) ∧ (n/m).primeFactors.card = 2 ∧ σ 1 n=2*n+1

theorem exists_iff_finite_tail : (∃ n, QuasiperfectNumbers.Quasiperfect n) ↔
    ∃ m : ℕ, 0 < m ∧ (candidates m).Nonempty := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨m,p,q,a,b,hm,hp,hq,hp2,hpq,ha,hb,hmp,hr,he⟩ := decompose h
    have H : QuasiperfectNumbers.Quasiperfect (m*p^a*q^b) := he ▸ h
    have bound := QuasiCompletion.quasiperfect_two_tail_bound hm hp hq hp2 hpq.le ha hb hmp hr H
    refine ⟨m,hm,n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
    have hdiv : n/m=p^a*q^b := by rw [he,Nat.mul_assoc,Nat.mul_div_cancel_left _ hm]
    rw [hdiv]
    refine ⟨⟨p^a*q^b,by rw [he];ring⟩, (hmp.pow_right a).mul_right ((Nat.coprime_mul_iff_left.mp hr).1.pow_right b),?_,h⟩
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)]
    simp [Nat.primeFactors_prime_pow, hp,hq,ha.ne',hb.ne',hpq.ne]
  · rintro ⟨m,_,n,hn⟩
    exact ⟨n,(Finset.mem_filter.mp hn).2.2.2.2⟩

end QuasiFinite
