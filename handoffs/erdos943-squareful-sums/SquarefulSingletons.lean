import PowerfulWitness

/-! Recover the squarefree singleton weight and remove it from either primitive coordinate. -/
namespace OMA.SquarefulSum
open Nat

theorem singleton_parts (n : ℕ) :
    ∃ s U : ℕ, n=s*U ∧ Squarefree s ∧ Powerful U ∧ s.Coprime U := by
  induction n using Nat.recOnPrimePow with
  | zero => exact ⟨1,0,by simp,squarefree_one,Nat.Full.zero_right _,by simp⟩
  | one => exact ⟨1,1,by simp,squarefree_one,Nat.Full.one_right _,by simp⟩
  | prime_pow_mul a p k hp hpa hk ih =>
    obtain ⟨s,U,rfl,hs,hU,co⟩ := ih
    have cp := hp.coprime_iff_not_dvd.mpr hpa
    obtain ⟨cps,cpU⟩ := Nat.coprime_mul_iff_right.mp cp
    by_cases one : k=1
    · subst k
      exact ⟨p*s,U,by simp [mul_assoc],(Nat.squarefree_mul cps).mpr ⟨hp.prime.squarefree,hs⟩,
        hU,Nat.coprime_mul_iff_left.mpr ⟨cpU,co⟩⟩
    · have hpk : Powerful (p^k) := by
        apply (powerful_iff _).mpr
        intro q hq h
        have hqp : q=p := (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h) |>.resolve_left hq.ne_one
        subst q
        exact pow_dvd_pow p (by omega)
      exact ⟨s,p^k*U,by ac_rfl,hs,powerful_times hpk hU,
        Nat.coprime_mul_iff_right.mpr ⟨cps.symm.pow_right _,co⟩⟩

theorem singleton_prime_iff {p s U : ℕ} (hp : p.Prime) (hs : Squarefree s)
    (hu : Powerful U) (co : s.Coprime U) :
    p ∣ s ↔ p ∣ s*U ∧ ¬ p^2 ∣ s*U := by
  constructor
  · intro h
    refine ⟨dvd_mul_of_dvd_left h _, ?_⟩
    intro h2
    have c := (co.coprime_dvd_left h).pow_left 2
    have hs2 := c.dvd_of_dvd_mul_right h2
    exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (by simpa [pow_two] using hs2)
  · rintro ⟨h,h2⟩
    rcases hp.dvd_mul.mp h with h | h
    · exact h
    · exact False.elim (h2 (dvd_mul_of_dvd_right ((powerful_iff _).mp hu p hp h) s))

theorem away_iff_weight_divides {g s U : ℕ} (hs : Squarefree s) (hu : Powerful U) (co : s.Coprime U) :
    AwayFrom g (s*U) ↔ s∣g := by
  constructor
  · intro away
    by_cases gz : g=0
    · simp [gz]
    rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff gz]
    intro p hp
    have data := Nat.mem_primeFactors.mp hp
    have hsingle := (singleton_prime_iff data.1 hs hu co).mp data.2.1
    exact Nat.mem_primeFactors.mpr ⟨data.1,by
      by_contra ng
      exact hsingle.2 (away p data.1 ng hsingle.1),gz⟩
  · intro h p hp ng hd
    by_contra h2
    exact ng (((singleton_prime_iff hp hs hu co).mpr ⟨hd,h2⟩).trans h)

theorem weight_unique {s t U V : ℕ} (eq : s*U=t*V) (hs : Squarefree s) (hu : Powerful U)
    (co : s.Coprime U) (ht : Squarefree t) (hv : Powerful V) (cv : t.Coprime V) : s=t ∧ U=V := by
  have E : s=t := (Nat.Squarefree.ext_iff hs ht).mpr (fun p hp => by
    rw [singleton_prime_iff hp hs hu co, singleton_prime_iff hp ht hv cv,eq])
  subst t
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs.ne_zero) eq⟩

theorem primitive_weighted_equation {g m u v : ℕ} (hm : u+v=m) (co : u.Coprime v)
    (hu : AwayFrom g u) (hv : AwayFrom g v) :
    ∃ s t U V : ℕ, u=s*U ∧ v=t*V ∧ s∣g ∧ t∣g ∧ s.Coprime t ∧ Squarefree s ∧ Squarefree t ∧
      Powerful U ∧ Powerful V ∧ s.Coprime U ∧ t.Coprime V ∧ s*U+t*V=m := by
  obtain ⟨s,U,rfl,hs,pU,sU⟩ := singleton_parts u
  obtain ⟨t,V,rfl,ht,pV,tV⟩ := singleton_parts v
  exact ⟨s,t,U,V,rfl,rfl,(away_iff_weight_divides hs pU sU).mp hu,
    (away_iff_weight_divides ht pV tV).mp hv,
    Nat.Coprime.of_dvd (dvd_mul_right s U) (dvd_mul_right t V) co,hs,ht,pU,pV,sU,tV,hm⟩

#print axioms weight_unique
#print axioms primitive_weighted_equation
end OMA.SquarefulSum
