import OMAReductions.R_oeis_a083561_R1

/-!
# An unconditional upper bound and failure of every translated wheel phase

Original statement by @Dugongue. The reduction proves the exact quadratic
formulas in the modulus-six model. The true sequence satisfies
8 a(n) ≤ 3n²+10n independent of asymptotic assumptions. Even the
residue-zero and residue-one model quadratics cannot both agree eventually
with a common integer translation.
-/

namespace OMA.CoprimeGreedyBounds
open OMA.S_oeis_a083561
open OMA.R_oeis_a083561_R1
open Filter Topology

private theorem next_cap (n B : ℕ) (h : ∀ j<n,a j≤B) : a n≤B+n := by
  by_cases hn : 2≤n
  · obtain ⟨k,_,hk,_,e⟩ := parent_exists n hn
    have := h k hk
    omega
  · interval_cases n <;> simp [a,seqRev]

private theorem odd_even_term (n : ℕ) (hn : 0<n) (he : 2∣n) : a n%2=1 := by
  have hc := term_coprime n hn
  by_contra h
  have ha : 2∣a n := by omega
  have hd := Nat.dvd_gcd he ha
  rw [hc.gcd_eq_one] at hd
  norm_num at hd

/-- Among the three consecutive indices even, odd, even, a maximizing
predecessor chain can use at most two. This yields an upper bound for
each of the four possible endpoints of the next block. -/
theorem four_step (m B : ℕ) (old : ∀ j≤4*m,a j≤B) :
    a (4*m+1)≤B+4*m+1 ∧ a (4*m+2)≤B+8*m+3 ∧
    a (4*m+3)≤B+12*m+6 ∧ a (4*m+4)≤B+12*m+8 := by
  have h1 := next_cap (4*m+1) B (by intro j hj;exact old j (by omega))
  have b1 (j : ℕ) (hj : j≤4*m+1) : a j≤B+4*m+1 := by
    by_cases h : j≤4*m
    · have := old j h;omega
    · have e : j=4*m+1 := by omega
      rw [e];omega
  have h2 := next_cap (4*m+2) (B+4*m+1) (by intro j hj;exact b1 j (by omega))
  have b2 (j : ℕ) (hj : j≤4*m+2) : a j≤B+8*m+3 := by
    by_cases h : j≤4*m+1
    · have := b1 j h;omega
    · have e : j=4*m+2 := by omega
      rw [e];omega
  have h3 := next_cap (4*m+3) (B+8*m+3) (by intro j hj;exact b2 j (by omega))
  refine ⟨by omega,by omega,by omega,?_⟩
  obtain ⟨k,_,hk,_,ek⟩ := parent_exists (4*m+4) (by omega)
  by_cases early : k≤4*m+2
  · have := b2 k early;omega
  · have ke : k=4*m+3 := by omega
    subst k
    obtain ⟨j,_,hj,_,ej⟩ := parent_exists (4*m+3) (by omega)
    have jearly : j≤4*m+1 := by
      by_contra! h
      have je : j=4*m+2 := by omega
      subst j
      have o₂ := odd_even_term (4*m+2) (by omega) (by omega)
      have o₄ := odd_even_term (4*m+4) (by omega) (by omega)
      omega
    have := b1 j jearly
    omega

theorem block_cap (m n : ℕ) (hn : n≤4*m) : a n≤6*m^2+2*m := by
  induction m generalizing n with
  | zero =>
    have : n=0 := by omega
    subst n;decide
  | succ m ih =>
    obtain ⟨h1,h2,h3,h4⟩ := four_step m (6*m^2+2*m) (fun j hj => ih j hj)
    have e : 6*(m+1)^2+2*(m+1)=(6*m^2+2*m)+(12*m+8) := by ring
    rw [e]
    by_cases old : n≤4*m
    · have := ih n old;omega
    · have cases : n=4*m+1 ∨ n=4*m+2 ∨ n=4*m+3 ∨ n=4*m+4 := by omega
      rcases cases with h|h|h|h <;> rw [h] <;> omega

/-- Universal upper bound on the actual recurrence, including the linear error. -/
theorem quadratic_upper (n : ℕ) : 8*a n≤3*n^2+10*n := by
  let m:=n/4
  let i:=n%4
  have hi : i≤3 := by dsimp [i];omega
  have ei : n=4*m+i := by dsimp [m,i];omega
  have h0 := block_cap m (4*m) le_rfl
  obtain ⟨h1,h2,h3,_⟩ := four_step m (6*m^2+2*m) (block_cap m)
  interval_cases i <;> rw [ei] <;> try simp only [Nat.add_zero]
  all_goals nlinarith

theorem normalized_eventual_upper {ε : ℝ} (pos : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (a n:ℝ)/((n:ℝ)^2/3)<9/8+ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4/ε)
  apply eventually_atTop.mpr
  refine ⟨max N 1,?_⟩
  intro n hn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have size : 4/ε<(n:ℝ) := hN.trans_le (by exact_mod_cast (le_max_left N 1).trans hn)
  have big := (div_lt_iff₀ pos).mp size
  have sq := mul_lt_mul_of_pos_right big np
  have up : 8*(a n:ℝ)≤3*(n:ℝ)^2+10*n := by exact_mod_cast quadratic_upper n
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith

end OMA.CoprimeGreedyBounds


namespace OMA.CoprimeGreedyBounds
open OMA.S_oeis_a083561
open OMA.R_oeis_a083561_R1

/-- Arbitrarily late, at least one of the model's residue-zero and residue-one
quadratics fails for any proposed common integral translation. -/
theorem no_fixed_translation (c : ℤ) (K : ℕ) :
    ∃ t≥K, (a (6*t+12):ℤ)≠12*(t:ℤ)^2+42*t+41+c ∨
           (a (6*t+13):ℤ)≠12*(t:ℤ)^2+54*t+63+c := by
  by_contra! h
  have v0 := (h K le_rfl).1
  have odd := odd_even_term (6*K+12) (by omega) (by omega)
  obtain ⟨u,eu⟩ : ∃ u:ℤ,c=2*u := ⟨c/2, by omega⟩
  have bad : c≠ -2 := by
    intro e
    have d : 3∣a (6*K+12) := by omega
    have d' := Nat.dvd_gcd (show 3∣6*K+12 by omega) d
    rw [(term_coprime (6*K+12) (by omega)).gcd_eq_one] at d'
    norm_num at d'
  let P:ℤ:=3*c+7
  let w:ℤ:=6*(u+1)^2+2*(u+1)
  have wp : 0≤w := by
    dsimp [w]
    nlinarith [sq_nonneg (6*(u+1)+1)]
  let v:ℤ:=(K:ℤ)+(6*(K:ℤ)+13)*w
  have kv : (K:ℤ)≤v := by dsimp [v];nlinarith [mul_nonneg (by positivity : 0≤6*(K:ℤ)+13) wp]
  let t:=v.toNat
  have tv : (t:ℤ)=v := Int.toNat_of_nonneg (by positivity)
  have kt : K≤t := by omega
  let n:=6*t+13
  have eqn : (n:ℤ)=(6*(K:ℤ)+13)*P^2 := by
    dsimp [n];rw [tv];dsimp [v,w,P];rw [eu];ring
  have hp : P∣(n:ℤ) := ⟨(6*(K:ℤ)+13)*P,by rw [eqn];ring⟩
  have point := (h t kt).2
  have ea : 3*(a n:ℤ)=(n:ℤ)*((n:ℤ)+1)+P := by
    change 3*(a (6*t+13):ℤ)=_
    rw [point]
    dsimp [n,P];ring
  have hpa : P∣3*(a n:ℤ) := ea ▸ dvd_add (dvd_mul_of_dvd_left hp _) (dvd_refl _)
  obtain ⟨x,y,bez⟩ := (term_coprime n (by dsimp [n];omega)).isCoprime
  have three : P∣(3:ℤ) := by
    have div : P∣(3*x)*(n:ℤ)+y*(3*(a n:ℤ)) :=
      dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right hpa _)
    have id : (3*x)*(n:ℤ)+y*(3*(a n:ℤ))=3*(x*(n:ℤ)+y*(a n:ℤ)) := by ring
    rwa [id,bez,mul_one] at div
  have one : P∣(1:ℤ) := by
    have div := dvd_sub (dvd_refl P) (dvd_mul_of_dvd_left three (c+2))
    have id : P-3*(c+2)=1 := by dsimp [P];ring
    rwa [id] at div
  have unt := Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr one)
  dsimp [P] at unt
  omega

end OMA.CoprimeGreedyBounds


theorem OMA.solution : OMA.R_oeis_a083561_R1.H1 := OMA.R_oeis_a083561_R1.model_verified
