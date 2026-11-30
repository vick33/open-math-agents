import OMAStatements.S_oeis_a261306

/-!
# Cloître's gcd countdown and the square-root barrier

Credit: @vick33, original statement @jarrettbranch.
Cloître proposed the zero-output conjecture in A261306/A186258.
M. F. Hasler's 2015 jump formula and @7fff-zip's desk note 798868 give the
starting description. This file verifies every skipped state, the full gcd
at a jump, and a local invariant that survives ordinary unit steps.

At index n put x=a(n), M=6(n+x)+5. During a unit countdown M is fixed.
A nonunit gcd g at offset d replaces x by x-d-g and M by M-6(g-1).
If the prospective terminal M is composite, it suffices to keep one prime
factor at most x. Such a factor is met before the countdown can reach zero.
A reset always starts above the square-root barrier. A nonunit jump with
M' < (x'+1)^2 is automatically safe. Only post-jump states on the other
side of that inequality can cause failure, precisely when M' is composite
and none of its prime factors are at most x'. H2 concerns just those states.
H1 covers the prefix through the twentieth zero output in A186258.
-/

namespace OMA.R_oeis_a261306_R2

open OMA.S_oeis_a261306

theorem step_positive {n x : ℕ} (hn : 0<n) (hx : a n=x) (hp : 0<x) :
    a (n+1)=x-Nat.gcd x (6*n+5) := by
  rw [a,if_neg (by omega),hx,← Int.ofNat_sub (Nat.gcd_le_left _ hp)]
  rfl

theorem step_zero {n : ℕ} (hn : 0<n) (hx : a n=0) : a (n+1)=6*n+5 := by
  rw [a,if_neg (by omega),hx,Nat.gcd_zero_left]
  simp only [Nat.cast_zero, zero_sub, Int.natAbs_neg]
  rfl

/-- Every skipped term up to the first nonunit gcd has its exact positive value. -/
theorem unit_run {n x m d : ℕ} (hn : 0<n) (hx : a n=x)
    (hm : m=6*(n+x)+5) (hd : d≤x)
    (hu : ∀ j<d, (x-j).Coprime m) :
    ∀ k≤d, a (n+k)=x-k := by
  intro k hk
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have hk' : k<d := by omega
    have old := ih (by omega)
    have hpos : 0<x-k := by omega
    have hmul : m = (6*(n+k)+5)+6*(x-k) := by omega
    have hunit := (hu k hk').gcd_eq_one
    rw [hmul,Nat.gcd_add_mul_right_right] at hunit
    rw [← Nat.add_assoc, step_positive (by omega) old hpos,hunit]
    omega

/-- All input prime factors can certify a gcd-one interval by residues, irrespective
of its numerical length. This is the direction needed to replay a factor jump. -/
theorem units_of_residues {x m d : ℕ} (hd : d≤x)
    (hr : ∀ p : ℕ, p.Prime → p ∣ m → d ≤ x%p) :
    ∀ j<d, (x-j).Coprime m := by
  intro j hj
  apply Nat.coprime_of_dvd
  intro p hp hxy hm
  have he := (Nat.modEq_iff_dvd' (show j≤x by omega)).mpr hxy
  have hres : j%p=x%p := he
  have := hr p hp hm
  have := Nat.mod_le j p
  omega

/-- A prime realizing the minimum remainder really divides the first exceptional
countdown value, so the accelerated update cannot step over a unit gcd. -/
theorem first_event_nonunit {x m p d : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (hd : d=x%p) (hlt : d < x) : 1 < Nat.gcd (x-d) m := by
  have he : d ≡ x [MOD p] := hd ▸ Nat.mod_modEq x p
  have hx := (Nat.modEq_iff_dvd' hlt.le).mp he
  have hg := Nat.dvd_gcd hx hm
  have le := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left m (by omega : 0 < x-d)) hg
  exact hp.one_lt.trans_le le

/-- If a divisor p of m attains the smallest residue, the first jump is at that
offset. The gcd, which need not be prime, determines both new coordinates. -/
theorem event {n x m d g : ℕ} (hn : 0<n) (hx : a n=x)
    (hm : m=6*(n+x)+5) (hd : d<x) (hu : ∀ j<d, (x-j).Coprime m)
    (hg : g=Nat.gcd (x-d) m) :
    a (n+d+1)=x-d-g ∧
    6*((n+d+1)+(x-d-g))+5=m-6*(g-1) ∧
    ∀ j≤d, 0<a (n+j) := by
  have run := unit_run hn hx hm hd.le hu
  have hpos : 0<x-d := by omega
  have hM : m=(6*(n+d)+5)+6*(x-d) := by omega
  have g1 : g=Nat.gcd (x-d) (6*(n+d)+5) := by
    simpa only [hM,Nat.gcd_add_mul_right_right] using hg
  have gle : g≤x-d := g1.trans_le (Nat.gcd_le_left _ hpos)
  have gp : 0<g := hg.symm ▸ Nat.gcd_pos_of_pos_left _ hpos
  refine ⟨?_,by omega,?_⟩
  · rw [step_positive (by omega) (run d le_rfl) hpos,←g1]
  · intro j hj
    rw [run j hj]
    omega

/-- Pairwise unit remainders determine the next zero, and none is skipped. -/
theorem terminal {n x m : ℕ} (hn : 0<n) (hx : a n=x) (hm : m=6*(n+x)+5)
    (hu : ∀ j<x, (x-j).Coprime m) :
    a (n+x)=0 ∧ (∀ j<x, 0<a (n+j)) ∧ 6*(n+x)+5=m := by
  have run := unit_run hn hx hm le_rfl hu
  refine ⟨by simpa using run x le_rfl, ?_, hm.symm⟩
  intro j hj
  rw [run j hj.le]
  omega

theorem terminal_prime {n x m : ℕ} (hn : 0<n) (hx : a n=x) (hm : m=6*(n+x)+5)
    (hp : m.Prime) :
    a (n+x)=0 ∧ (∀ j<x, 0<a (n+j)) ∧ 6*(n+x)+5=m := by
  apply terminal hn hx hm
  intro j hj
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro bad
  have := Nat.le_of_dvd (show 0<x-j by omega) bad
  omega

/-- A composite terminal modulus can occur only below the square-root barrier.
Every positive integer up to x occurs in the final unit run. -/
theorem terminal_composite_bound {m x : ℕ} (hm : 1 < m) (hc : ¬ m.Prime)
    (hu : ∀ j<x, (x-j).Coprime m) : (x+1)^2 ≤ m := by
  have fp := Nat.minFac_prime (show m≠1 by omega)
  have fd := Nat.minFac_dvd m
  have hx : x < m.minFac := by
    by_contra! h
    have r := hu (x-m.minFac) (by have := fp.pos; omega)
    have eq : x-(x-m.minFac)=m.minFac := by omega
    rw [eq] at r
    exact fp.coprime_iff_not_dvd.mp r fd
  exact (Nat.pow_le_pow_left (by omega : x + 1 ≤ m.minFac) 2).trans
    (Nat.minFac_sq_le_self (by omega) hc)

private def Safe (m x : ℕ) : Prop := m.Prime ∨ ∃ p, p.Prime ∧ p ∣ m ∧ p ≤ x

/-- Conversely, validity of the original conjecture prevents every reachable
composite budget from having all its prime factors above the countdown value. -/
theorem small_factor_of_composite (global : ∀ k : ℕ, 1 ≤ k → a k=0 → (6*k+5).Prime)
    {n x m : ℕ} (hn : 0<n) (hx : a n=x) (hm : m=6*(n+x)+5) (hc : ¬ m.Prime) :
    ∃ p, p.Prime ∧ p ∣ m ∧ p ≤ x := by
  by_contra no
  have hu := units_of_residues (d:=x) (m:=m) le_rfl (by
    intro p hp hd
    have big : x < p := by
      by_contra! small
      exact no ⟨p,hp,hd,small⟩
    rw [Nat.mod_eq_of_lt big])
  obtain ⟨hz,_,he⟩ := terminal hn hx hm hu
  exact hc (he ▸ global (n+x) (by omega) hz)

private theorem safe_of_barrier {m x : ℕ} (hm : 1 < m) (large : m < (x+1)^2) : Safe m x := by
  by_cases hp : m.Prime
  · exact Or.inl hp
  · have f := Nat.minFac_sq_le_self (by omega : 0 < m) hp
    have le : m.minFac ≤ x := by
      by_contra! h
      have := Nat.pow_le_pow_left (by omega : x+1 ≤ m.minFac) 2
      omega
    exact Or.inr ⟨m.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd m, le⟩

private theorem unit_preserves {m x : ℕ} (h : Safe m x) (unit : x.gcd m = 1) :
    Safe m (x-1) := by
  rcases h with hp | ⟨p,hp,hm,hl⟩
  · exact Or.inl hp
  · have ne : p ≠ x := by
      rintro rfl
      have hd := Nat.dvd_gcd (dvd_refl _) hm
      rw [unit] at hd
      exact hp.not_dvd_one hd
    exact Or.inr ⟨p,hp,hm,by omega⟩

private theorem safe_prime {m : ℕ} (h : Safe m 0) : m.Prime := by
  rcases h with h | ⟨p,hp,_,h⟩
  · exact h
  · have := hp.pos
    omega

/-- After a reset, the new budget is 7q+6 and is already below the
square of the remaining countdown plus one, regardless of primality of q. -/
private theorem reset_safe (n : ℕ) (hn : 0 < n) :
    Safe (6*((n+1)+(6*n+5))+5) (6*n+5) := by
  apply safe_of_barrier (by omega)
  nlinarith [Nat.zero_le (n*n)]

/-- The twentieth zero in A186258 has output 92493174561607361. -/
private def bound : ℕ := 15415529093601226

private theorem safe_step {n : ℕ} (hn : bound ≤ n)
    (later : 0 < a n → let g := Nat.gcd (a n) (6*n+5)
      let x := a n-g
      let m := 6*((n+1)+x)+5
      1 < g → (x+1)^2 ≤ m → m.Prime ∨ ∃ p, p.Prime ∧ p ∣ m ∧ p ≤ x)
    (h : Safe (6*(n+a n)+5) (a n)) :
    Safe (6*((n+1)+a (n+1))+5) (a (n+1)) := by
  have npos : 0<n := by unfold bound at hn; omega
  by_cases zero : a n=0
  · rw [step_zero npos zero]
    exact reset_safe n npos
  · have pos : 0<a n := by omega
    let g := Nat.gcd (a n) (6*n+5)
    have gp : 0<g := Nat.gcd_pos_of_pos_left _ pos
    have e : a (n+1)=a n-g := step_positive npos rfl pos
    rw [e]
    by_cases one : g=1
    · have eq : 6*((n+1)+(a n-g))+5=6*(n+a n)+5 := by omega
      rw [eq,one]
      apply unit_preserves h
      rw [show 6*(n+a n)+5=(6*n+5)+6*a n by omega,Nat.gcd_add_mul_right_right]
      exact one
    · by_cases size : 6*((n+1)+(a n-g))+5 < ((a n-g)+1)^2
      · exact safe_of_barrier (by omega) size
      · exact later pos (by omega) (Nat.le_of_not_gt size)

def H1 : Prop := a 15415529093601226 = 0 ∧
  ∀ n : ℕ, 1 ≤ n → n ≤ 15415529093601226 → a n=0 → (6*n+5).Prime

/-- Only genuine post-jump states inside the square-root barrier remain.
At such a state the alternative asks for one small prime factor or primality. -/
def H2 : Prop :=
  ∀ n : ℕ, 15415529093601226 ≤ n → 0 < a n →
  let g := Nat.gcd (a n) (6*n+5)
  let x := a n-g
  let m := 6*((n+1)+x)+5
  1 < g → (x+1)^2 ≤ m → m.Prime ∨ ∃ p, p.Prime ∧ p ∣ m ∧ p ≤ x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261306.main := by
  intro small later n hn zero
  by_cases low : n ≤ bound
  · exact small.2 n hn low zero
  · have hb : Safe (6*(bound+a bound)+5) (a bound) := by
      rw [show a bound=0 from small.1,Nat.add_zero]
      exact Or.inl (small.2 bound (by decide) le_rfl small.1)
    have hs : ∀ k ≥ bound, Safe (6*(k+a k)+5) (a k) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hb
      | succ k hle ih => exact safe_step hle (later k hle) ih
    have h := hs n (by omega)
    rw [zero,Nat.add_zero] at h
    exact safe_prime h

end OMA.R_oeis_a261306_R2
