import Mathlib
open Finset

namespace OMA.AlmostPrimeGap

def omegaCount (x : ℕ) := x.primeFactorsList.length

theorem count_mul {u v : ℕ} (hu : 0<u) (hv : 0<v) :
    omegaCount (u*v)=omegaCount u+omegaCount v := by
  simpa [omegaCount] using (Nat.perm_primeFactorsList_mul hu.ne' hv.ne').length_eq

theorem count_prime_mul {p t : ℕ} (hp : p.Prime) (ht : 0<t) :
    omegaCount (p*t)=omegaCount t+1 := by
  rw [count_mul hp.pos ht]
  simp [omegaCount,Nat.primeFactorsList_prime hp,Nat.add_comm]

def Gap (k n m : ℕ) : Prop :=
  omegaCount m=k ∧ omegaCount (m+n)=k ∧ ∀t,m<t → t < m+n → omegaCount t≠k

theorem divided_interval {p x n k : ℕ} (hp : p.Prime) (hx : 0<x) (px : p∣x)
    (H₀ : omegaCount x=k+1) (H₁ : omegaCount (x+p*n)=k+1)
    (hi : ∀y, x<y → y<x+p*n → p∣y → omegaCount y≠k+1) :
    ∃ m, p*m=x ∧ Gap k n m := by
  obtain ⟨m,rfl⟩ := px
  have hm : 0 < m := by by_contra! h;simp [Nat.eq_zero_of_le_zero h] at hx
  have h0 := count_prime_mul hp hm
  have h1 := count_prime_mul hp (show 0 < m+n by omega)
  rw [Nat.mul_add] at h1
  refine ⟨m,rfl,by omega,by omega,?_⟩
  intro t ht hb hk
  have ht' := count_prime_mul hp (show 0<t by omega)
  have hab := hi (p*t) (Nat.mul_lt_mul_of_pos_left ht hp.pos)
    (by simpa [Nat.mul_add] using Nat.mul_lt_mul_of_pos_left hb hp.pos) (dvd_mul_right _ _)
  omega

/-- Among at least two active sites x, x+2n, x+5n, a neighboring pair of
active sites on the common numerator line gives an actual gap n after
division by 2, 3 or 5. This includes the case 5 divides 2n. -/
theorem protected_triangle (x n k : ℕ) (hx : 0<x) (hn : 0<n)
    (p2 : 2∣x) (p3 : 3∣x+2*n) (p5 : 5∣x)
    (pairs : (omegaCount x=k+1 ∧ omegaCount (x+2*n)=k+1) ∨
      (omegaCount x=k+1 ∧ omegaCount (x+5*n)=k+1) ∨
      (omegaCount (x+2*n)=k+1 ∧ omegaCount (x+5*n)=k+1))
    (protect : ∀y, x<y → y<x+5*n → y≠x+2*n → omegaCount y≠k+1) :
    ∃ m, x ≤ 5*m ∧ Gap k n m := by
  have left (h0 : omegaCount x=k+1) (h1 : omegaCount (x+2*n)=k+1) :
      ∃ m,x ≤ 5*m ∧ Gap k n m := by
    obtain ⟨m,hm,hg⟩ := divided_interval Nat.prime_two hx p2 h0 h1
      (fun y hy hb _ => protect y hy (by omega) (by omega))
    exact ⟨m,by omega,hg⟩
  have right (h0 : omegaCount (x+2*n)=k+1) (h1 : omegaCount (x+5*n)=k+1) :
      ∃ m,x ≤ 5*m ∧ Gap k n m := by
    have eq : x+2*n+3*n=x+5*n := by omega
    obtain ⟨m,hm,hg⟩ := divided_interval (show Nat.Prime 3 by decide) (by omega) p3 h0 (eq ▸ h1)
      (fun y hy hb _ => protect y (by omega) (by omega) (by omega))
    exact ⟨m,by omega,hg⟩
  rcases pairs with h|h|h
  · exact left h.1 h.2
  · by_cases mid : omegaCount (x+2*n)=k+1
    · exact left h.1 mid
    · obtain ⟨m,hm,hg⟩ := divided_interval (show Nat.Prime 5 by decide) hx p5 h.1 h.2
        (fun y hy hb _ => by by_cases e:y=x+2*n;exact e ▸ mid;exact protect y hy hb e)
      exact ⟨m,by omega,hg⟩
  · exact right h.1 h.2

end OMA.AlmostPrimeGap
