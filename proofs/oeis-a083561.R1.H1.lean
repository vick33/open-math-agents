import OMAReductions.R_oeis_a083561_R1

/-!
# An unconditional upper bound and failure of every translated wheel phase

Original statement by @Dugongue. The reduction proves the exact quadratic
formulas in the modulus-six model. The true sequence satisfies
8 a(n) ≤ 3n²+10n independent of asymptotic assumptions. Even the
residue-zero and residue-one model quadratics cannot both agree eventually
with a common integer translation. In fact arbitrarily late model errors
reach (n−23)/2, and smooth quadratic errors reach (n−4)/6.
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


namespace OMA.CoprimeGreedyBounds
open OMA.S_oeis_a083561
open OMA.R_oeis_a083561_R1

private def window (t i : ℕ) : ℕ := 12*t^2+match i with
  | 0 => 42*t+41 | 1 => 54*t+63 | 2 => 60*t+77
  | 3 => 66*t+92 | 4 => 66*t+93 | 5 => 72*t+110
  | 6 => 66*t+95 | 7 => 78*t+129 | 8 => 84*t+149
  | 9 => 90*t+170 | 10 => 90*t+171 | _ => 96*t+194

private theorem next_window (t i : ℕ) (hi : i<6) :
    window t (6+i)=window (t+1) i := by
  interval_cases i <;> simp [window] <;> ring

private def possible (i j : ℕ) : Prop :=
  match i with
  | 6 => j=2 | 7 => j=5 | 8 => j=7 | 9 => j=8 | 10 => j=8 | _ => j=9 ∨ j=10

private def Nearby (t : ℕ) : Prop :=
  ∀ i≤11, a (6*t+12+i)≤window t i+3*t ∧ window t i≤a (6*t+12+i)+3*t

private def Earlier (t : ℕ) : Prop := ∀ k<6*t+12,a k≤12*t^2+48*t+50+3*t

private theorem locate (t i k : ℕ) (lo : 6 ≤ i) (hi : i≤11) (hk : k<6*t+12+i)
    (e : a (6*t+12+i)=6*t+12+i+a k) (old : Earlier t) (near : Nearby t) :
    ∃ j, k=6*t+12+j ∧ possible i j := by
  have v := near i hi
  by_cases early : k<6*t+12
  · have u := old k early
    interval_cases i <;> simp only [window] at v <;> omega
  · let j:=k-(6*t+12)
    have ek : k=6*t+12+j := by dsimp [j];omega
    have lj : j≤11 := by omega
    refine ⟨j,ek,?_⟩
    rw [ek] at e hk
    have u := near j lj
    clear near old early ek
    interval_cases i <;> interval_cases j <;> simp only [window,possible] at * <;> first | decide | omega

private def delta (t i : ℕ) : ℤ := (a (6*t+12+i):ℤ)-window t i

private theorem delta_next (t i : ℕ) (hi : i<6) : delta t (6+i)=delta (t+1) i := by
  unfold delta
  rw [next_window t i hi]
  rw [show 6*t+12+(6+i)=6*(t+1)+12+i by omega]

private theorem close_links (t : ℕ) (old : Earlier t) (near : Nearby t) :
    delta (t+1) 0=delta t 2 ∧ delta (t+1) 1=delta t 5 ∧
    delta (t+1) 2=delta (t+1) 1 ∧ delta (t+1) 3=delta (t+1) 2 ∧
    delta (t+1) 4=delta (t+1) 2 ∧
    (delta (t+1) 5=delta (t+1) 2 ∨ delta (t+1) 5=delta (t+1) 2-1) := by
  have par (i : ℕ) (lo : 6 ≤ i) (hi : i≤11) :
      ∃ j, possible i j ∧ a (6*t+12+i)=6*t+12+i+a (6*t+12+j) := by
    obtain ⟨k,_,hk,_,e⟩ := parent_exists (6*t+12+i) (by omega)
    obtain ⟨j,r,hj⟩ := locate t i k lo hi hk e old near
    exact ⟨j,hj,r ▸ e⟩
  obtain ⟨j6,p6,e6⟩ := par 6 (by decide) (by decide)
  obtain ⟨j7,p7,e7⟩ := par 7 (by decide) (by decide)
  obtain ⟨j8,p8,e8⟩ := par 8 (by decide) (by decide)
  obtain ⟨j9,p9,e9⟩ := par 9 (by decide) (by decide)
  obtain ⟨j10,p10,e10⟩ := par 10 (by decide) (by decide)
  obtain ⟨j11,p11,e11⟩ := par 11 (by decide) (by decide)
  change j6=2 at p6
  subst j6
  change j7=5 at p7
  subst j7
  change j8=7 at p8
  subst j8
  change j9=8 at p9
  subst j9
  change j10=8 at p10
  subst j10
  change j11=9 ∨ j11=10 at p11
  rw [← delta_next t 0 (by decide),← delta_next t 1 (by decide),
      ← delta_next t 2 (by decide),← delta_next t 3 (by decide),
      ← delta_next t 4 (by decide),← delta_next t 5 (by decide)]
  rcases p11 with p|p <;> subst j11 <;> simp only [delta,window] <;> norm_num1 <;> omega

end OMA.CoprimeGreedyBounds


namespace OMA.CoprimeGreedyBounds
open OMA.S_oeis_a083561

private theorem delta_even (t : ℕ) : delta t 2%2=0 := by
  have h := odd_even_term (6*t+12+2) (by omega) (by omega)
  simp only [delta,window]
  omega

/-- Some discrepancies are at least half the index minus an absolute constant, arbitrarily
far out. The original and the model therefore cannot agree to o(n). -/
theorem infinitely_linear (K : ℕ) : ∃ t≥K, ∃ i<6,
    2*a (6*t+12+i)+23 ≥ 2*window t i+(6*t+12+i) ∨
    2*window t i+23 ≥ 2*a (6*t+12+i)+(6*t+12+i) := by
  by_contra! h
  let C:= ∑ j ∈ Finset.range (6*K+12), a j
  let T:=max (max K C) 1
  have Ks : K≤T := by dsimp [T];omega
  have Cs : C≤T := by dsimp [T];omega
  have one : 1≤T := by dsimp [T];omega
  have near (t : ℕ) (ht : T≤t) : Nearby t := by
    intro i hi
    by_cases small : i<6
    · obtain ⟨u,v⟩ := h t (by omega) i small
      omega
    · let j:=i-6
      have hj : j<6 := by dsimp [j];omega
      have ej : i=6+j := by dsimp [j];omega
      obtain ⟨u,v⟩ := h (t+1) (by omega) j hj
      rw [ej,next_window t j hj,show 6*t+12+(6+j)=6*(t+1)+12+j by omega]
      omega
  have old (t : ℕ) (ht : T≤t) : Earlier t := by
    intro k hk
    by_cases small : k<6*K+12
    · have hC : a k≤C := Finset.single_le_sum (f:=a) (fun j _ => Nat.zero_le _)
        (Finset.mem_range.mpr small)
      omega
    · let u:=(k-12)/6
      let i:=(k-12)%6
      have hi : i<6 := by dsimp [i];omega
      have eq : k=6*u+12+i := by dsimp [u,i];omega
      have hu : K≤u := by omega
      have ut : u+1≤t := by omega
      have hq := Nat.pow_le_pow_left ut 2
      have bound : window u i≤12*(u+1)^2+48*(u+1)+50 := by
        interval_cases i <;> simp only [window] <;> nlinarith
      obtain ⟨e,_⟩ := h u hu i hi
      rw [←eq] at e
      omega
  have step (t : ℕ) (ht : T≤t) := close_links t (old t ht) (near t ht)
  have constant (t : ℕ) (ht : T+1≤t) : delta t 2=delta (T+1) 2 := by
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      have ep : t=(t-1)+1 := by omega
      have s := step (t-1) (by omega)
      rw [←ep] at s
      obtain ⟨_,_,_,_,_,alt⟩ := s
      obtain ⟨_,e1,e2,_,_,_⟩ := step t (by omega)
      have hd := delta_even t
      have hn := delta_even (t+1)
      omega
  obtain ⟨t,ht,v⟩ := no_fixed_translation (delta (T+1) 2) (T+2)
  have ht' : T+1≤t-1 := by omega
  have ep : t=(t-1)+1 := by omega
  have s := step (t-1) (by omega)
  rw [←ep] at s
  obtain ⟨e0,_,e2,_,_,_⟩ := s
  have z0 := constant (t-1) ht'
  have z1 := constant t (by omega)
  have h0 : delta t 0=delta (T+1) 2 := e0.trans z0
  have h1 : delta t 1=delta (T+1) 2 := e2.symm.trans z1
  change (a (6*t+12):ℤ)-((12*t^2+(42*t+41):ℕ):ℤ)=delta (T+1) 2 at h0
  change (a (6*t+13):ℤ)-((12*t^2+(54*t+63):ℕ):ℤ)=delta (T+1) 2 at h1
  rcases v with v|v
  · apply v
    push_cast at h0
    linarith
  · apply v
    push_cast at h1
    linarith

end OMA.CoprimeGreedyBounds


namespace OMA.CoprimeGreedyBounds
open OMA.S_oeis_a083561
open OMA.R_oeis_a083561_R1

private def smoothError (n : ℕ) : ℤ := 3*(a n:ℤ)-(n:ℤ)^2

/-- A maximizing edge cannot have the ideal lag 3/2 of the smooth quadratic.
The two endpoint errors must absorb a quantity of linear size. -/
theorem smooth_edge (n k : ℕ) (hk : k<n) (edge : a n=n+a k) :
    (n:ℤ)-4 ≤ |smoothError n|+|smoothError k| := by
  have disp : smoothError n-smoothError k=3*(n:ℤ)+(k:ℤ)^2-(n:ℤ)^2 := by
    unfold smoothError;rw [edge];push_cast;ring
  have up := le_abs_self (smoothError n)
  have dn := neg_abs_le (smoothError n)
  have up' := le_abs_self (smoothError k)
  have dn' := neg_abs_le (smoothError k)
  by_cases near : k+1=n
  · have eq : (k:ℤ)+1=n := by exact_mod_cast near
    rw [←eq] at disp ⊢
    nlinarith
  · have kle : (k:ℤ)≤(n:ℤ)-2 := by omega
    have q : (k:ℤ)^2≤((n:ℤ)-2)^2 := by gcongr
    nlinarith

/-- Infinitely often the true value differs from n²/3 by at least (n−4)/6. -/
theorem smooth_fluctuations (K : ℕ) : ∃ n≥K, (n:ℤ)≤2*|smoothError n|+4 := by
  by_contra! h
  let C:= ∑ j ∈ Finset.range K, (smoothError j).natAbs
  let n:=2*C+K+10
  have hn : K≤n := by dsimp [n];omega
  obtain ⟨k,_,hk,_,edge⟩ := parent_exists n (by dsimp [n];omega)
  have jump := smooth_edge n k hk edge
  have u := h n hn
  by_cases large : K≤k
  · have v := h k large
    omega
  · have cap : (smoothError k).natAbs≤C :=
      Finset.single_le_sum (f:=fun i => (smoothError i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have cap' : |smoothError k|≤(C:ℤ) := by
      simpa only [Int.natCast_natAbs] using (show ((smoothError k).natAbs:ℤ)≤C by exact_mod_cast cap)
    dsimp [n] at jump u
    omega

end OMA.CoprimeGreedyBounds


theorem OMA.solution : OMA.R_oeis_a083561_R1.H1 := OMA.R_oeis_a083561_R1.model_verified
