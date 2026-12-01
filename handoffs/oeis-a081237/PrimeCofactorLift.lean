import Mathlib

namespace OMA.MobiusGoldbach

open ArithmeticFunction

theorem goldbach_lift_count {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hcp : d.Coprime p) :
    ((Finset.range p).filter (fun q => q.Prime ∧ (2*p-q).Prime)).card ≤
    d.primeFactors.card + ((Finset.Ioo 0 (d*p)).filter (fun k =>
      moebius (d*p-k) = moebius (d*p) ∧ moebius (d*p) = moebius (d*p+k))).card := by
  classical
  let P := (Finset.range p).filter (fun q => q.Prime ∧ (2*p-q).Prime)
  let A := (Finset.Ioo 0 (d*p)).filter (fun k =>
    moebius (d*p-k) = moebius (d*p) ∧ moebius (d*p) = moebius (d*p+k))
  let good := fun q : ℕ => ¬q ∣ d ∧ ¬(2*p-q) ∣ d
  change P.card ≤ d.primeFactors.card + A.card
  have prop {q : ℕ} (h : q ∈ P) : q < p ∧ q.Prime ∧ (2*p-q).Prime := by
    obtain ⟨qr,h⟩ := Finset.mem_filter.mp h
    exact ⟨Finset.mem_range.mp qr,h⟩
  have countBad : (P.filter (fun q => ¬good q)).card ≤ d.primeFactors.card := by
    apply Finset.card_le_card_of_injOn (fun q => if q ∣ d then q else 2*p-q)
    · intro q hq
      obtain ⟨hP,hb⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq,hprime,hr⟩ := prop hP
      by_cases h : q ∣ d
      · simp [h,Nat.mem_primeFactors,hprime,hd.ne']
      · have hr' : 2*p-q ∣ d := by by_contra hn; exact hb ⟨h,hn⟩
        simpa [h,Nat.mem_primeFactors,hr,hd.ne'] using hr'
    · intro a ha b hb eq
      have ha' := (prop (Finset.mem_filter.mp ha).1).1
      have hb' := (prop (Finset.mem_filter.mp hb).1).1
      change (if a ∣ d then a else 2*p-a) = (if b ∣ d then b else 2*p-b) at eq
      split_ifs at eq <;> omega
  have countGood : (P.filter good).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun q => d*(p-q))
    · intro q hq
      obtain ⟨hP,hl⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq,hprime,hr⟩ := prop hP
      have hq0 := hprime.pos
      have hk0 := Nat.mul_pos hd (by omega : 0 < p-q)
      have hklt := (Nat.mul_lt_mul_left hd).mpr (by omega : p-q < p)
      have hlhs : d*p-d*(p-q) = d*q := by rw [← Nat.mul_sub]; congr 1; omega
      have hrhs : d*p+d*(p-q) = d*(2*p-q) := by rw [← Nat.mul_add]; congr 1; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk0,hklt⟩,?_⟩
      rw [hlhs,hrhs,isMultiplicative_moebius.map_mul_of_coprime hcp,
        isMultiplicative_moebius.map_mul_of_coprime (hprime.coprime_iff_not_dvd.mpr hl.1).symm,
        isMultiplicative_moebius.map_mul_of_coprime (hr.coprime_iff_not_dvd.mpr hl.2).symm,
        moebius_apply_prime hp,moebius_apply_prime hprime,moebius_apply_prime hr]
      exact ⟨rfl,rfl⟩
    · intro a ha b hb eq
      have ha' := (prop (Finset.mem_filter.mp ha).1).1
      have hb' := (prop (Finset.mem_filter.mp hb).1).1
      have := Nat.eq_of_mul_eq_mul_left hd eq
      omega
  have := Finset.card_filter_add_card_filter_not (s := P) good
  omega

end OMA.MobiusGoldbach
