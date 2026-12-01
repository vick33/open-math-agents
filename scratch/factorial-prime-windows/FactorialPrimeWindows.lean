import Mathlib

/-!
For any fixed cutoff, an infinite progression of primes avoids prime
factorial residues at both the start and the Wilson-reflected end.
The argument uses a reduced CRT progression and Dirichlet's theorem.
The Wilson reflection is the same one used in @ordinarybob's R2
reduction for mse-1838931.R1.H2.
-/

namespace OMA.FactorialPrimeWindows

open Nat
open scoped BigOperators

/-- Reciprocal Wilson reflection, written without division. -/
theorem wilson_reflection {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p) :
    (((p-1-k).factorial : ℕ) : ZMod p) * (k.factorial : ZMod p) =
      (-1 : ZMod p)^(k+1) := by
  induction k with
  | zero => simp [ZMod.wilsons_lemma p]
  | succ k ih =>
    have hk' : k < p := by omega
    have hs : p-1-k = p-1-(k+1)+1 := by omega
    have hnat : ((p-1-k : ℕ) : ZMod p) = -((k : ZMod p)+1) := by
      push_cast [Nat.cast_sub (show k ≤ p-1 by omega),
        Nat.cast_sub (show 1 ≤ p by omega)]
      rw [ZMod.natCast_self]
      ring
    have hf :
        (((p-1-k).factorial : ℕ) : ZMod p) =
          -((k : ZMod p)+1) * (((p-1-(k+1)).factorial : ℕ) : ZMod p) := by
      rw [← hnat]
      nth_rw 1 [hs]
      rw [Nat.factorial_succ,Nat.cast_mul,← hs]
    have he := ih hk'
    rw [hf] at he
    change (((p-1-(k+1)).factorial : ℕ) : ZMod p) * ((k+1).factorial : ZMod p) =
      (-1 : ZMod p)^((k+1)+1)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    linear_combination -he

private theorem residue_eq_of_cast_eq {p u v : ℕ} (hv : v < p) (h : (u : ZMod p) = (v : ZMod p)) :
    u % p = v := ((ZMod.natCast_eq_natCast_iff' _ _ _).mp h).trans (Nat.mod_eq_of_lt hv)

/-- On p = k!r+1 the tail representatives are the explicit consecutive
linear expressions furnished by the parity of k. -/
theorem tail_representatives {p k r : ℕ} [Fact p.Prime] (hk : k < p) (hk2 : 2 ≤ k)
    (hr : 0 < r) (h : p = k.factorial*r+1) :
    (Even k → (p-1-k).factorial % p = r) ∧
      (Odd k → (p-1-k).factorial % p = (k.factorial-1)*r+1) := by
  have hp : p.Prime := Fact.out
  have hf2 : 2 ≤ k.factorial := by
    simpa using Nat.factorial_le hk2
  have hn : (k.factorial : ZMod p) ≠ 0 := by
    intro hn'
    exact (not_le_of_gt hk) (hp.dvd_factorial.mp ((ZMod.natCast_eq_zero_iff _ _).mp hn'))
  have hlin : (k.factorial : ZMod p)*(r : ZMod p) = -1 := by
    have hh := congrArg (fun x : ℕ => (x : ZMod p)) h
    simp only [ZMod.natCast_self,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hh
    linear_combination -hh
  have hsmall : r < p := by
    have hmul := Nat.mul_le_mul_right r (show 1 ≤ k.factorial by omega)
    rw [h]
    omega
  constructor
  · intro he
    have heq := wilson_reflection hk
    rw [pow_succ,he.neg_one_pow,one_mul] at heq
    apply residue_eq_of_cast_eq hsmall
    exact mul_right_cancel₀ hn (by simpa [mul_comm] using heq.trans hlin.symm)
  · intro ho
    let q := (k.factorial-1)*r+1
    have hq : q < p := by
      have hh := Nat.mul_lt_mul_of_pos_right (show k.factorial-1 < k.factorial by omega) hr
      dsimp [q]
      omega
    have hC : (q : ZMod p) = ((k.factorial : ZMod p)-1)*(r : ZMod p)+1 := by
      dsimp [q]
      push_cast [Nat.cast_sub (show 1 ≤ k.factorial by omega)]
      norm_num
    have hpq : (q : ZMod p)*(k.factorial : ZMod p)=1 := by
      rw [hC]
      linear_combination ((k.factorial : ZMod p)-1)*hlin
    have hoq := wilson_reflection hk
    rw [pow_succ,ho.neg_one_pow,neg_mul_neg,one_mul] at hoq
    apply residue_eq_of_cast_eq hq
    exact mul_right_cancel₀ hn (hoq.trans hpq.symm)


private noncomputable def largerPrime (n : ℕ) : ℕ :=
  (Nat.exists_infinite_primes (n+1)).choose

private theorem largerPrime_spec (n : ℕ) :
    n < largerPrime n ∧ (largerPrime n).Prime :=
  (Nat.exists_infinite_primes (n+1)).choose_spec

private noncomputable def increasingPrimes (bound : ℕ) : ℕ → ℕ
  | 0 => largerPrime bound
  | i+1 => largerPrime (increasingPrimes bound i)

private theorem increasingPrimes_prime (bound i : ℕ) : (increasingPrimes bound i).Prime := by
  cases i with
  | zero => exact (largerPrime_spec bound).2
  | succ i => exact (largerPrime_spec _).2

private theorem increasingPrimes_strict (bound : ℕ) : StrictMono (increasingPrimes bound) := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact (largerPrime_spec _).1

private theorem increasingPrimes_gt (bound i : ℕ) : bound < increasingPrimes bound i :=
  (largerPrime_spec bound).1.trans_le ((increasingPrimes_strict bound).monotone (Nat.zero_le i))

/-- A finite family of linear forms A_i p+1 can be given fixed proper
prime divisors along one reduced progression for the prime p. The
auxiliary primes exceed the prescribed modulus and the coefficients. -/
theorem linear_divisor_progression (C : ℕ) (hC : 0 < C) (s : Finset ℕ) (A : ℕ → ℕ)
    (hA : ∀ i ∈ s, 0 < A i) :
    ∃ M a B : ℕ, 0 < M ∧ a.Coprime M ∧ ∀ p : ℕ, B < p → p ≡ a [MOD M] →
      p ≡ 1 [MOD C] ∧
        ∀ i ∈ s, ∃ q : ℕ, q.Prime ∧ C < q ∧ A i < q ∧ 2*q < p ∧ q ∣ A i*p+1 := by
  classical
  let bound := C+s.sup A
  let q := increasingPrimes bound
  have qPrime (i : ℕ) : (q i).Prime := increasingPrimes_prime _ _
  have qC (i : ℕ) : C < q i := by
    exact (Nat.le_add_right C _).trans_lt (increasingPrimes_gt bound i)
  have qA (i : ℕ) (hi : i ∈ s) : A i < q i := by
    have hh : A i ≤ s.sup A := Finset.le_sup hi
    exact (hh.trans (Nat.le_add_left _ _)).trans_lt (increasingPrimes_gt bound i)
  let r (i : ℕ) : ℕ := ((-((A i : ZMod (q i))⁻¹)) : ZMod (q i)).val
  have linear (i : ℕ) (hi : i ∈ s) : q i ∣ A i*r i+1 := by
    let : Fact (q i).Prime := ⟨qPrime i⟩
    have hAn : (A i : ZMod (q i)) ≠ 0 := by
      intro h
      exact (not_le_of_gt (qA i hi)) (Nat.le_of_dvd (hA i hi)
        ((ZMod.natCast_eq_zero_iff _ _).mp h))
    have hr : (r i : ZMod (q i)) = -((A i : ZMod (q i))⁻¹) :=
      ZMod.natCast_zmod_val _
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hr,mul_neg,mul_inv_cancel₀ hAn,neg_add_cancel]
  have rCoprime (i : ℕ) (hi : i ∈ s) : (r i).Coprime (q i) := by
    apply Nat.Coprime.symm
    apply (qPrime i).coprime_iff_not_dvd.mpr
    intro hr
    have hh := Nat.dvd_sub (linear i hi) (dvd_mul_of_dvd_right hr (A i))
    rw [Nat.add_sub_cancel_left] at hh
    exact (qPrime i).not_dvd_one hh
  have pairwise : Set.Pairwise (s : Set ℕ) (fun i j => (q i).Coprime (q j)) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (qPrime i) (qPrime j)).mpr
      (fun he => hij ((increasingPrimes_strict bound).injective he))
  let R := Nat.chineseRemainderOfFinset r q s (fun i _ => (qPrime i).ne_zero) pairwise
  let M := ∏ i ∈ s, q i
  have hM : 0 < M := Finset.prod_pos (fun i _ => (qPrime i).pos)
  have hCM : C.Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i _
    exact ((qPrime i).coprime_iff_not_dvd.mpr
      (fun h => (not_le_of_gt (qC i)) (Nat.le_of_dvd hC h))).symm
  have hRM : R.val.Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    rw [Nat.coprime_iff_gcd_eq_one,(R.property i hi).gcd_eq]
    exact (rCoprime i hi).gcd_eq_one
  let T := Nat.chineseRemainder hCM 1 R.val
  have hT : T.val.Coprime (C*M) := by
    apply Nat.coprime_mul_iff_right.mpr
    constructor
    · rw [Nat.coprime_iff_gcd_eq_one,T.property.1.gcd_eq,Nat.gcd_one_left]
    · rw [Nat.coprime_iff_gcd_eq_one,T.property.2.gcd_eq]
      exact hRM.gcd_eq_one
  let upper := q (s.sup id)
  refine ⟨C*M,T.val,2*upper,Nat.mul_pos hC hM,hT,?_⟩
  intro p hp hprog
  refine ⟨(hprog.of_dvd (dvd_mul_right _ _)).trans T.property.1,?_⟩
  intro i hi
  have hqi : q i ≤ upper := (increasingPrimes_strict bound).monotone (Finset.le_sup (f := id) hi)
  have hlt : 2*q i < p :=
    (Nat.mul_le_mul_left 2 hqi).trans_lt hp
  have hQ : q i ∣ M := Finset.dvd_prod_of_mem q hi
  have hpR : p ≡ R.val [MOD M] := (hprog.of_dvd (dvd_mul_left _ _)).trans T.property.2
  have hpi : p ≡ r i [MOD q i] := (hpR.of_dvd hQ).trans (R.property i hi)
  have h0 := Nat.modEq_zero_iff_dvd.mpr (linear i hi)
  have hdvd := Nat.modEq_zero_iff_dvd.mp (((hpi.mul_left (A i)).add_right 1).trans h0)
  exact ⟨q i,qPrime i,qC i,qA i hi,hlt,hdvd⟩


private theorem not_prime_of_divisor {n q : ℕ} (hq : 2 ≤ q) (hl : q < n) (hd : q ∣ n) :
    ¬ n.Prime := fun hn => (Nat.prime_def_lt'.mp hn).2 q hq hl hd

private theorem trailing_zero_one {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) :
    ¬ ((p-1).factorial % p).Prime ∧ ¬ ((p-1-1).factorial % p).Prime := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := by omega
  have hcast : ((p-1 : ℕ) : ZMod p) = -1 := by
    simp [Nat.cast_sub hp1]
  have h0 := residue_eq_of_cast_eq (by omega : p-1<p) ((ZMod.wilsons_lemma p).trans hcast.symm)
  have hopen : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := hopen
  have hdiv : 2 ∣ p-1 := ⟨k,by omega⟩
  have h1 := wilson_reflection (p := p) (k := 1) (by omega)
  have hcast1 : ((p-1-1).factorial : ZMod p) = (1:ℕ) := by
    norm_num at h1 ⊢
    exact h1
  have h1' := residue_eq_of_cast_eq (by omega : 1<p) hcast1
  rw [h0,h1']
  exact ⟨not_prime_of_divisor (by decide : 2≤2) (by omega) hdiv,by decide⟩

/-- No fixed window at the start and end of the factorial sequence
always supplies a prime residue. There are arbitrarily large prime
moduli for which both windows fail simultaneously. -/
def WindowsFail (p K : ℕ) : Prop :=
  K+5 < p ∧ (∀ m : ℕ, 3 ≤ m → m ≤ K → ¬ (m.factorial % p).Prime) ∧
    (∀ k ≤ K, ¬ ((p-1-k).factorial % p).Prime)

/-- A single reduced arithmetic progression makes both fixed windows
fail at every sufficiently large prime in that progression. -/
theorem windows_fail_on_reduced_progression (K : ℕ) :
    ∃ M a B : ℕ, 0 < M ∧ a.Coprime M ∧
      ∀ p : ℕ, B < p → p.Prime → p ≡ a [MOD M] → WindowsFail p K := by
  let F := K.factorial
  let s := (Finset.Icc 3 K).filter (fun k => Odd k)
  let A (k : ℕ) := k.factorial-1
  have hA (k : ℕ) (hk : k ∈ s) : 0 < A k := by
    have hk3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hkf : 6 ≤ k.factorial := by
      rw [← show (3:ℕ).factorial = 6 by decide]
      exact Nat.factorial_le hk3
    dsimp [A]
    omega
  obtain ⟨M,a,B,hM,hcop,hforms⟩ :=
    linear_divisor_progression (4*F) (by dsimp [F]; positivity) s A hA
  refine ⟨M,a,max B (4*F+K+5),hM,hcop,?_⟩
  intro p hp hpr hprog
  have hlarge : 4*F+K+5 < p := (le_max_right _ _).trans_lt hp
  obtain ⟨hprog,hformes⟩ := hforms p ((le_max_left _ _).trans_lt hp) hprog
  let : Fact p.Prime := ⟨hpr⟩
  refine ⟨by omega,?_,?_⟩
  · intro j hj hjK
    have hfj : j.factorial ≤ F := Nat.factorial_le hjK
    have hjf : 6 ≤ j.factorial := by
      rw [← show (3:ℕ).factorial = 6 by decide]
      exact Nat.factorial_le hj
    rw [Nat.mod_eq_of_lt (by omega : j.factorial < p)]
    exact not_prime_of_divisor (by decide : 2≤2) (by omega) (Nat.dvd_factorial (by decide) (by omega))
  · intro k hk
    have hp5 : 5 < p := by omega
    rcases (show k=0 ∨ k=1 ∨ 2≤k by omega) with rfl | rfl | hk2
    · simpa using (trailing_zero_one hp5).1
    · exact (trailing_zero_one hp5).2
    have hfk : 2 ≤ k.factorial := by simpa using Nat.factorial_le hk2
    have hfkF : k.factorial ≤ F := Nat.factorial_le hk
    obtain ⟨v,hv⟩ := Nat.factorial_dvd_factorial hk
    have hv' : F = k.factorial*v := hv
    have hv0 : 0 < v := by
      have hF : 0 < F := Nat.factorial_pos K
      by_contra hv0
      have hvz : v=0 := by omega
      simp [hvz] at hv'
      omega
    obtain ⟨u,hu⟩ := hprog.symm.dvd'
    have hpre : p = (4*F)*u+1 := by omega
    have hu0 : 0 < u := by
      by_contra hu0
      have huz : u=0 := by omega
      simp [huz] at hpre
      omega
    let r := 4*(v*u)
    have hr : r ≥ 4 := by
      have hh := Nat.mul_le_mul_left 4 (show 1 ≤ v*u from Nat.mul_pos hv0 hu0)
      simpa [r] using hh
    have hp_repr : p = k.factorial*r+1 := by
      rw [hpre,hv']
      dsimp [r]
      ring
    have hrefl := tail_representatives (p := p) (k := k) (r := r)
      (by omega) hk2 (by omega) hp_repr
    rcases Nat.even_or_odd k with he | ho
    · rw [hrefl.1 he]
      exact not_prime_of_divisor (by decide : 2≤2) (by omega : 2<r)
        ((by decide : 2 ∣ 4).trans (dvd_mul_right _ _))
    · have hks : k ∈ s := by
        have hk3 : 3≤k := by
          have ht := Nat.odd_iff.mp ho
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk3,hk⟩,ho⟩
      obtain ⟨q,hq,hqF,_,hqp,hdvd⟩ := hformes k hks
      let w := (k.factorial-1)*r+1
      have hw : q < w := by
        have hl : k.factorial ≤ 2*(k.factorial-1) := by omega
        have hmul := Nat.mul_le_mul_right r hl
        have hcalc : 2*w = (2*(k.factorial-1))*r+2 := by dsimp [w]; ring
        omega
      have hwcalc : k.factorial*w = A k * p+1 := by
        dsimp [w,A]
        rw [hp_repr]
        calc
          _ = (k.factorial-1)*(k.factorial*r)+k.factorial := by ring
          _ = _ := by rw [Nat.mul_add,Nat.mul_one]; omega
      have hqmul : q ∣ k.factorial*w := hwcalc.symm ▸ hdvd
      have hd : q ∣ w := (hq.dvd_mul.mp hqmul).resolve_left (fun h => by
        have hh := Nat.le_of_dvd (Nat.factorial_pos k) h
        omega)
      rw [hrefl.2 ho]
      exact not_prime_of_divisor hq.two_le hw hd


/-- Both windows fail simultaneously at arbitrarily large prime moduli. -/
theorem arbitrarily_large_prime_avoiding_windows (K L : ℕ) :
    ∃ p > L, p.Prime ∧ WindowsFail p K := by
  obtain ⟨M,a,B,hM,hcop,h⟩ := windows_fail_on_reduced_progression K
  obtain ⟨p,hp,hprime,hclass⟩ := Nat.forall_exists_prime_gt_and_modEq (max B L)
    hM.ne' hcop
  exact ⟨p,(le_max_right _ _).trans_lt hp,hprime,
    h p ((le_max_left _ _).trans_lt hp) hprime hclass⟩

end OMA.FactorialPrimeWindows

#print axioms OMA.FactorialPrimeWindows.tail_representatives

#print axioms OMA.FactorialPrimeWindows.linear_divisor_progression
#print axioms OMA.FactorialPrimeWindows.windows_fail_on_reduced_progression
#print axioms OMA.FactorialPrimeWindows.arbitrarily_large_prime_avoiding_windows
