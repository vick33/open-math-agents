import OMAStatements.S_oeis_a083561

/-!
# A083561 and the greedy recurrence with only the primes 2 and 3 tested

The true sequence satisfies log(a(n))/log(n) → 2 at every index.
Every prime power is a strict record, including along each fixed
multiple-index subsequence. The model has six exact quadratic formulas. Its true maximizing-predecessor
discrepancies give a necessary and sufficient condition for the conjectured
asymptotic, even though exact model values fail on at least 27 of every 210
successive indices beyond the initial range.

Original statement by @Dugongue. The earlier desk note by nijv reported approximate
modulus-six behavior numerically. Source: https://oeis.org/A083561 .
-/
namespace OMA.R_oeis_a083561_R1
open OMA.S_oeis_a083561

private theorem seed_mem (n : ℕ) : 1 ∈ seqRev n := by
  induction n with
  | zero => simp [seqRev]
  | succ n ih => exact List.mem_cons_of_mem _ ih

private theorem fold_upper (l : List ℕ) (u : ℕ) : u ≤ l.foldl max u := by
  induction l generalizing u with
  | nil => exact le_rfl
  | cons x l ih => exact (le_max_left u x).trans (ih _)

private theorem mem_le_fold {v : ℕ} (u : ℕ) {l : List ℕ} (hv : v∈l) :
    v ≤ l.foldl max u := by
  induction l generalizing u with
  | nil => simp at hv
  | cons x l ih =>
    rcases List.mem_cons.mp hv with e | h
    · subst v;exact (le_max_right u x).trans (fold_upper _ _)
    · exact ih _ h

private theorem fold_attained (l : List ℕ) (u : ℕ) :
    l.foldl max u=u ∨ l.foldl max u∈l := by
  induction l generalizing u with
  | nil => exact Or.inl rfl
  | cons v l ih =>
    rcases ih (max u v) with e | h
    · rcases le_total u v with hv | hu
      · exact Or.inr (List.mem_cons.mpr (Or.inl (e.trans (max_eq_right hv))))
      · exact Or.inl (e.trans (max_eq_left hu))
    · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem seqRev_mem {v : ℕ} (n : ℕ) (h : v∈seqRev n) :
    ∃ k, 1≤k ∧ k≤n+1 ∧ a k=v := by
  induction n with
  | zero =>
    have e : v=1 := by simpa [seqRev] using h
    exact ⟨1,by omega,by omega,e.symm⟩
  | succ n ih =>
    rcases List.mem_cons.mp h with e|h'
    · exact ⟨n+2,by omega,by omega,e.symm⟩
    · obtain ⟨k,hk,hkn,he⟩ := ih h'
      exact ⟨k,hk,by omega,he⟩

/-- Each true term comes from an earlier maximizing predecessor with coprime value. -/
theorem parent_exists (n : ℕ) (hn : 2≤n) :
    ∃ k, 1≤k ∧ k<n ∧ n.Coprime (a k) ∧ a n=n+a k := by
  obtain ⟨j,rfl⟩ : ∃ j,n=j+2 := ⟨n-2,by omega⟩
  let l := (seqRev j).filter (fun v => Nat.Coprime (j+2) v)
  have seed : 1∈l := by simp [l,seed_mem]
  have h := mem_le_fold 0 seed
  obtain e|hv := fold_attained l 0
  · omega
  · obtain ⟨old,co⟩ := List.mem_filter.mp hv
    obtain ⟨k,hk,hj,he⟩ := seqRev_mem j old
    refine ⟨k,hk,by omega,?_,?_⟩
    · rw [he];simpa using co
    · rw [he];rfl

theorem term_coprime (n : ℕ) (hn : 0<n) : n.Coprime (a n) := by
  by_cases one : n=1
  · subst n;simp
  · obtain ⟨k,_,_,hp,he⟩ := parent_exists n (by omega)
    rw [he]
    simpa [Nat.coprime_iff_gcd_eq_one] using hp

end OMA.R_oeis_a083561_R1


namespace OMA.R_oeis_a083561_R1
open OMA.S_oeis_a083561

/-- Running maxima over all prior values, odd ones, values coprime to 3, and
values coprime to 6. The last field records the term at the current index. -/
private structure Wheel where
  all : ℕ
  odd : ℕ
  nonthree : ℕ
  unit : ℕ
  last : ℕ
  deriving DecidableEq

private def wheelStep (n : ℕ) (s : Wheel) : Wheel :=
  let v := n + if n%2=0 then (if n%3=0 then s.unit else s.odd)
               else (if n%3=0 then s.nonthree else s.all)
  ⟨max s.all v, if v%2=1 then max s.odd v else s.odd,
   if v%3≠0 then max s.nonthree v else s.nonthree,
   if v%2=1 ∧ v%3≠0 then max s.unit v else s.unit, v⟩

/-- The greedy recurrence with only the primes 2 and 3 tested. -/
private def wheel : ℕ → Wheel
  | 0 => ⟨0,0,0,0,0⟩
  | 1 => ⟨1,1,1,1,1⟩
  | n+2 => wheelStep (n+2) (wheel (n+1))

private def b (n : ℕ) : ℕ := (wheel n).last

private def frame (t i : ℕ) : Wheel :=
  let v := 12*t^2
  let m := v+48*t+50
  let z := v+42*t+41
  let a₁ := v+54*t+63
  let a₂ := v+60*t+77
  let a₃ := v+66*t+92
  let a₄ := v+66*t+93
  let a₅ := v+72*t+110
  match i with
  | 0 => ⟨m,z,m,z,z⟩
  | 1 => ⟨a₁,a₁,m,z,a₁⟩
  | 2 => ⟨a₂,a₂,a₂,a₂,a₂⟩
  | 3 => ⟨a₃,a₂,a₃,a₂,a₃⟩
  | 4 => ⟨a₄,a₄,a₃,a₂,a₄⟩
  | _ => ⟨a₅,a₄,a₅,a₂,a₅⟩

private theorem next_frame (t i : ℕ) (hi : i<5) :
    wheelStep (6*t+12+(i+1)) (frame t i)=frame t (i+1) := by
  interval_cases i <;>
    simp (disch := omega) [frame,wheelStep,Nat.add_mod,Nat.mul_mod] <;> ring

private theorem last_frame (t : ℕ) :
    wheelStep (6*t+18) (frame t 5)=frame (t+1) 0 := by
  simp (disch := omega) [frame,wheelStep,Nat.add_mod,Nat.mul_mod]
  ring_nf
  simp

private theorem wheel_succ {n : ℕ} (h : 0<n) : wheel (n+1)=wheelStep (n+1) (wheel n) := by
  cases n with
  | zero => omega
  | succ k => rfl

private theorem frame_run (t : ℕ) (h : wheel (6*t+12)=frame t 0) :
    ∀ i≤5, wheel (6*t+12+i)=frame t i := by
  intro i
  induction i with
  | zero => simpa using h
  | succ i ih =>
    intro hi
    rw [← Nat.add_assoc,wheel_succ (by omega),ih (by omega),Nat.add_assoc]
    exact next_frame t i (by omega)

theorem at_frame (t i : ℕ) (hi : i≤5) : wheel (6*t+12+i)=frame t i := by
  have blocks : ∀ s, wheel (6*s+12)=frame s 0 := by
    intro s
    induction s with
    | zero => decide +kernel
    | succ s ih =>
      have eo := frame_run s ih 5 (by omega)
      have e : 6*(s+1)+12=(6*s+12+5)+1 := by omega
      rw [e,wheel_succ (by omega),eo]
      exact last_frame s
  exact frame_run t (blocks t) i hi

theorem wheel_polynomials (t : ℕ) :
    b (6*t+12)=12*t^2+42*t+41 ∧
    b (6*t+13)=12*t^2+54*t+63 ∧
    b (6*t+14)=12*t^2+60*t+77 ∧
    b (6*t+15)=12*t^2+66*t+92 ∧
    b (6*t+16)=12*t^2+66*t+93 ∧
    b (6*t+17)=12*t^2+72*t+110 := by
  have v (i : ℕ) (hi : i≤5) : b (6*t+12+i)=(frame t i).last := by
    rw [b,at_frame t i hi]
  exact ⟨v 0 (by decide),v 1 (by decide),v 2 (by decide),v 3 (by decide),v 4 (by decide),v 5 (by decide)⟩

end OMA.R_oeis_a083561_R1


namespace OMA.R_oeis_a083561_R1
open OMA.S_oeis_a083561
open Filter Topology

theorem wheel_bounds (n : ℕ) (hn : 12≤n) :
    n^2 ≤ 3*b n+5*n ∧ 3*b n ≤ n^2+5*n := by
  let t:=(n-12)/6
  let i:=(n-12)%6
  have hi : i≤5 := by dsimp [i];omega
  have eq : n=6*t+12+i := by dsimp [t,i];omega
  rw [eq,b,at_frame t i hi]
  interval_cases i <;> simp only [frame] <;> constructor <;> nlinarith

theorem wheel_converges :
    Tendsto (fun n : ℕ => (b n : ℝ)/((n:ℝ)^2/3)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨N,hN⟩ := exists_nat_gt (5/ε)
  apply eventually_atTop.mpr
  refine ⟨max N 12,?_⟩
  intro n hn
  have ge : 12≤n := (le_max_right _ _).trans hn
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have size : 5/ε < (n:ℝ) := hN.trans_le (by exact_mod_cast (le_max_left N 12).trans hn)
  have big := (div_lt_iff₀ pos).mp size
  have sq := mul_lt_mul_of_pos_right big npos
  obtain ⟨lo,up⟩ := wheel_bounds n ge
  have lo' : (n:ℝ)^2≤3*(b n:ℝ)+5*n := by exact_mod_cast lo
  have up' : 3*(b n:ℝ)≤(n:ℝ)^2+5*n := by exact_mod_cast up
  rw [Real.dist_eq,abs_lt]
  constructor
  · apply (lt_sub_iff_add_lt).mpr
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith
  · apply (sub_lt_iff_lt_add).mpr
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith

/-- Exact, independently checkable classes on which the true recurrence
must differ from its modulus-six greedy approximation. -/
private def obstructed (n : ℕ) : Prop :=
  (n%6=0 ∧ 5∣n) ∨ ((n%6=1 ∨ n%6=2 ∨ n%6=4 ∨ n%6=5) ∧ 7∣n)

private instance (n : ℕ) : Decidable (obstructed n) := by unfold obstructed;infer_instance

theorem count_obstructions : ((Finset.range 210).filter obstructed).card=27 := by decide +kernel

theorem obstructed_period (n : ℕ) : obstructed (n+210) ↔ obstructed n := by
  unfold obstructed
  omega

private theorem seven_prod (n u x : ℕ) (hn : 7∣n) (e : 3*x=n*(n+u)+7) : 7∣x := by
  have h : 7∣3*x := e ▸ dvd_add (dvd_mul_of_dvd_left hn _) (dvd_refl _)
  exact ((Nat.Prime.dvd_mul (by decide : Nat.Prime 7)).mp h).resolve_left (by decide)

theorem forced_difference (n : ℕ) (hn : 12≤n) (ho : obstructed n) : a n≠b n := by
  intro equal
  have co := term_coprime n (by omega)
  rw [equal] at co
  have cannot (p : ℕ) (hp : p.Prime) (hd : p∣n) (hb : p∣b n) : False := by
    have := Nat.dvd_gcd hd hb
    rw [co.gcd_eq_one] at this
    exact hp.not_dvd_one this
  let t:=(n-12)/6
  let i:=(n-12)%6
  have hi : i≤5 := by dsimp [i];omega
  have ei : n=6*t+12+i := by dsimp [t,i];omega
  have value : b n=(frame t i).last := by rw [ei,b,at_frame t i hi]
  rcases ho with ⟨h0,h5⟩|⟨hr,h7⟩
  · have iz : i=0 := by omega
    apply cannot 5 (by decide) h5
    rw [value,iz]
    have eq : (frame t 0).last=(6*t+12)*(2*t+3)+5 := by simp [frame];ring
    rw [eq]
    apply dvd_add _ (dvd_refl _)
    apply dvd_mul_of_dvd_left
    omega
  · apply cannot 7 (by decide) h7
    rw [value]
    interval_cases i
    · omega
    · apply seven_prod n 1 _ h7;rw [ei];simp [frame];ring
    · apply seven_prod n 2 _ h7;rw [ei];simp [frame];ring
    · omega
    · apply seven_prod n 1 _ h7;rw [ei];simp [frame];ring
    · apply seven_prod n 2 _ h7;rw [ei];simp [frame];ring

end OMA.R_oeis_a083561_R1


namespace OMA.R_oeis_a083561_R1
open OMA.S_oeis_a083561
open Filter Topology

/-- The maximizing predecessor in the modulus-six model from index 18. -/
private def referenceParent (n : ℕ) : ℕ :=
  n - (if n%6=0 then 4 else if n%6=1 ∨ n%6=4 then 2 else 1)

theorem model_parent (n : ℕ) (hn : 18≤n) : b n=n+b (referenceParent n) := by
  let t:=(n-18)/6
  let i:=(n-18)%6
  have hi : i≤5 := by dsimp [i];omega
  have ei : n=6*t+18+i := by dsimp [t,i];omega
  rcases wheel_polynomials t with ⟨v0,v1,v2,v3,v4,v5⟩
  rcases wheel_polynomials (t+1) with ⟨w0,w1,w2,w3,w4,w5⟩
  interval_cases i
  · have ee : n=6*(t+1)+12 := by omega
    have ep : referenceParent n=6*t+14 := by unfold referenceParent;split_ifs <;> omega
    rw [ep,ee,w0,v2]
    ring
  · have ee : n=6*(t+1)+13 := by omega
    have ep : referenceParent n=6*t+17 := by unfold referenceParent;split_ifs <;> omega
    rw [ep,ee,w1,v5]
    ring
  · have ee : n=6*(t+1)+14 := by omega
    have ep : referenceParent n=6*(t+1)+13 := by unfold referenceParent;split_ifs <;> omega
    rw [ep,ee,w2,w1]
    ring
  · have ee : n=6*(t+1)+15 := by omega
    have ep : referenceParent n=6*(t+1)+14 := by unfold referenceParent;split_ifs <;> omega
    rw [ep,ee,w3,w2]
    ring
  · have ee : n=6*(t+1)+16 := by omega
    have ep : referenceParent n=6*(t+1)+14 := by unfold referenceParent;split_ifs <;> omega
    rw [ep,ee,w4,w2]
    ring
  · have ee : n=6*(t+1)+17 := by omega
    have ep : referenceParent n=6*(t+1)+16 := by unfold referenceParent;split_ifs <;> omega
    rw [ep,ee,w5,w4]
    ring

/-- Select an index attaining the maximum in the original recurrence. -/
private noncomputable def parent (n : ℕ) : ℕ :=
  if h : 2≤n then (parent_exists n h).choose else 0

theorem parent_spec (n : ℕ) (h : 2≤n) :
    1≤parent n ∧ parent n<n ∧ n.Coprime (a (parent n)) ∧ a n=n+a (parent n) := by
  rw [parent,dif_pos h]
  exact (parent_exists n h).choose_spec

/-- The signed loss along a true maximizing chain. At each step compare the
model values of the true and predicted predecessors; these differences may
have either sign. The base case accounts for the first seventeen indices. -/
private noncomputable def discrepancy (n : ℕ) : ℤ :=
  if _h : 18≤n then
    (b (parent n) : ℤ)-b (referenceParent n)+discrepancy (parent n)
  else (a n : ℤ)-b n
termination_by n
decreasing_by exact (parent_spec n (by omega)).2.1

def H1 : Prop :=
  (∀ n≥18, b n=n+b (referenceParent n)) ∧
  Tendsto (fun n : ℕ => (b n : ℝ)/((n:ℝ)^2/3)) atTop (𝓝 1)

/-- The weighted, signed discrepancies of true maximizing predecessors cancel
to lower order than n². No density-one agreement of individual terms is assumed. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ => (discrepancy n : ℝ)/((n:ℝ)^2/3)) atTop (𝓝 0)

theorem model_verified : H1 := ⟨model_parent,wheel_converges⟩

theorem reconstruct (h : ∀ n≥18,b n=n+b (referenceParent n)) (n : ℕ) :
    (a n : ℤ)-b n=discrepancy n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [discrepancy]
    split_ifs with hn
    · obtain ⟨_,lt,_,ea⟩ := parent_spec n (by omega)
      have eb := h n hn
      have ep := ih (parent n) lt
      omega
    · rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083561.main := by
  rintro ⟨model,hm⟩ h
  have hs := hm.add h
  rw [add_zero] at hs
  apply hs.congr
  intro n
  have eq : (a n : ℝ)-(b n : ℝ)=(discrepancy n : ℝ) := by exact_mod_cast reconstruct model n
  rw [←add_div]
  congr 1
  linarith

theorem necessary (target : type_of% @OMA.S_oeis_a083561.main) : H2 := by
  have hs := target.sub wheel_converges
  rw [sub_self] at hs
  apply hs.congr
  intro n
  have eq : (a n : ℝ)-(b n : ℝ)=(discrepancy n : ℝ) := by exact_mod_cast reconstruct model_parent n
  rw [←sub_div,eq]

end OMA.R_oeis_a083561_R1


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

theorem odd_even_term (n : ℕ) (hn : 0<n) (he : 2∣n) : a n%2=1 := by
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

private theorem sequence_mem (k j : ℕ) (hk : 1≤k) (hj : k≤j+1) : a k∈seqRev j := by
  induction j with
  | zero =>
    have e : k=1 := by omega
    subst k;decide
  | succ j ih =>
    by_cases h : k≤j+1
    · exact List.mem_cons_of_mem _ (ih h)
    · have e : k=j+2 := by omega
      subst k
      exact List.mem_cons_self

private theorem member_le_fold {v : ℕ} (u : ℕ) {l : List ℕ} (hv : v∈l) :
    v ≤ l.foldl max u := by
  have above (x : ℕ) (L : List ℕ) : x≤L.foldl max x := by
    induction L generalizing x with
    | nil => exact le_rfl
    | cons h t ih => exact (le_max_left _ _).trans (ih _)
  induction l generalizing u with
  | nil => simp at hv
  | cons x l ih =>
    rcases List.mem_cons.mp hv with e | h
    · subst v;exact (le_max_right u x).trans (above _ _)
    · exact ih _ h

theorem candidate_le (n k : ℕ) (hk : 1≤k) (hn : k<n) (hc : n.Coprime (a k)) :
    n+a k≤a n := by
  obtain ⟨j,rfl⟩ : ∃ j,n=j+2 := ⟨n-2,by omega⟩
  have mem := sequence_mem k j hk (by omega)
  have f : a k ∈ (seqRev j).filter (fun v => Nat.Coprime (j+2) v) := by
    simp [mem];exact hc
  exact Nat.add_le_add_left (member_le_fold 0 f) _

/-- All prime-power indices are strict record positions. A parent value v is
coprime to its child's value s+v. If the child is divisible by p, v is
therefore an admissible candidate at the later prime-power index. -/
theorem prime_power_record (p e s : ℕ) (hp : p.Prime) (hs : s<p^e) : a s<a (p^e) := by
  by_cases zero : e=0
  · subst e
    have es : s=0 := by simpa using hs
    subst s;simp only [pow_zero];decide
  have np := Nat.one_lt_pow zero hp.one_lt
  by_cases pos : 1 ≤ s
  · by_cases hd : p∣a s
    · have not1 : s≠1 := by
        intro eq;subst s;exact hp.not_dvd_one hd
      obtain ⟨k,hk,hks,co,edge⟩ := parent_exists s (by omega)
      have ca : (a s).Coprime (a k) := by rw [edge,Nat.coprime_add_self_left];exact co
      have nod : ¬p∣a k := by
        intro d
        have g := Nat.dvd_gcd hd d
        rw [ca.gcd_eq_one] at g
        exact hp.not_dvd_one g
      have can := candidate_le (p^e) k hk (by omega) ((hp.coprime_iff_not_dvd.mpr nod).pow_left e)
      omega
    · have can := candidate_le (p^e) s pos hs ((hp.coprime_iff_not_dvd.mpr hd).pow_left e)
      omega
  · have es : s=0 := by omega
    subst s
    have can := candidate_le (p^e) 1 (by decide) np (by change (p^e).Coprime 1;simp)
    change 0<_
    omega

theorem prime_record {p : ℕ} (hp : p.Prime) (s : ℕ) (hs : s<p) : a s<a p := by
  simpa only [pow_one] using prime_power_record p 1 s hp (by simpa only [pow_one] using hs)

/-- Of two distinct primes above any earlier index k, one is coprime to a(k)
because their product exceeds a(k). Each prime is itself a record. -/
theorem prime_pair_gain (k p q : ℕ) (hk : 1≤k) (hkp : k<p) (hpq : p<q)
    (hp : p.Prime) (hq : q.Prime) : a k+p≤a q := by
  by_cases co : p.Coprime (a k)
  · have h := candidate_le p k hk hkp co
    have h' := prime_record hq p hpq
    omega
  · have pd : p∣a k := by simpa [hp.coprime_iff_not_dvd] using co
    have qnd : ¬q∣a k := by
      intro qd
      have both := ((Nat.coprime_primes hp hq).mpr (by omega)).mul_dvd_of_dvd_of_dvd pd qd
      have ak : 0<a k := by
        by_cases e : k=1
        · subst k;decide
        · have cv := candidate_le k 1 (by decide) (by omega) (by change k.Coprime 1;simp)
          omega
      have prod := Nat.le_of_dvd ak both
      have cap := quadratic_upper k
      have lhs : (k+1)*(k+1)≤p*q := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have h := candidate_le q k hk (by omega) (hq.coprime_iff_not_dvd.mpr qnd)
    omega

/-- At the (2m)-th prime in zero-based indexing, the sequence dominates
the sum of the odd-indexed earlier primes. -/
theorem prime_sum_lower (m : ℕ) :
    (∑ j ∈ Finset.range m, Nat.nth Nat.Prime (2*j+1)) ≤ a (Nat.nth Nat.Prime (2*m)) := by
  have inc : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h := prime_pair_gain (Nat.nth Nat.Prime (2*m)) (Nat.nth Nat.Prime (2*m+1))
      (Nat.nth Nat.Prime (2*(m+1))) (Nat.prime_nth_prime _).one_le
      (inc (by omega)) (inc (by omega)) (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)
    omega

end OMA.CoprimeGreedyBounds


namespace OMA.CoprimeGreedyBounds
open OMA.S_oeis_a083561

private theorem prime_interval_run (j x m : ℕ) (hx : x≤Nat.nth Nat.Prime j) :
    m*x≤a (Nat.nth Nat.Prime (j+2*m)) := by
  have inc : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  induction m with
  | zero => simp
  | succ m ih =>
    have h := prime_pair_gain (Nat.nth Nat.Prime (j+2*m)) (Nat.nth Nat.Prime (j+2*m+1))
      (Nat.nth Nat.Prime (j+2*(m+1))) (Nat.prime_nth_prime _).one_le
      (inc (by omega)) (inc (by omega)) (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)
    have h' := hx.trans (inc.monotone (show j≤j+2*m+1 by omega))
    rw [Nat.add_mul,one_mul]
    omega

/-- An explicit finite lower bound in terms of the number of primes in (x,p^e]. -/
theorem prime_power_interval (p e x : ℕ) (hp : p.Prime) :
    x*((p^e).primeCounting-x.primeCounting-2)≤2*a (p^e) := by
  let c:=(p^e).primeCounting
  let j:=x.primeCounting
  by_cases few : c≤j+2
  · have eq : (p^e).primeCounting-x.primeCounting-2=0 := by dsimp [c,j] at few;omega
    rw [eq,mul_zero];omega
  · let m:=(c-j-1)/2
    have low : x+1≤Nat.nth Nat.Prime j := Nat.le_nth_count Nat.infinite_setOfPred_prime (x+1)
    have run := prime_interval_run j x m (by omega)
    have num : j+2*m<c := by dsimp [m];omega
    have endp : Nat.nth Nat.Prime (j+2*m)<p^e+1 := Nat.nth_lt_of_lt_count num
    have cap : a (Nat.nth Nat.Prime (j+2*m))≤a (p^e) := by
      by_cases eq : Nat.nth Nat.Prime (j+2*m)=p^e
      · rw [eq]
      · exact (prime_power_record p e _ hp (by omega)).le
    have cnt : c-j-2≤2*m := by dsimp [m];omega
    calc
      _ ≤ x*(2*m) := Nat.mul_le_mul_left x cnt
      _ = 2*(m*x) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (run.trans cap)

end OMA.CoprimeGreedyBounds


namespace OMA.CoprimeGreedyBounds
open OMA.S_oeis_a083561
open Filter Real

set_option maxRecDepth 4096 in
/-- All sufficiently large prime powers have values at least a constant
times n²/log n. Only elementary Chebyshev bounds for prime counts enter. -/
theorem prime_power_logarithmic_lower : ∃ N : ℕ, ∀ p e : ℕ, p.Prime → N≤p^e →
    ((p^e:ℕ):ℝ)^2 ≤ 2048*(a (p^e):ℝ)*Real.log ((p^e:ℕ):ℝ) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  obtain ⟨K,hK⟩ := exists_nat_ge R
  refine ⟨64*(K+65536),?_⟩
  intro p e hp hn
  let n:=p^e
  let x:=n/64
  let D:=n.primeCounting-x.primeCounting-2
  have large : 64*(K+65536)≤n := hn
  have xK : K≤x := by dsimp [x];omega
  have xBig : 128≤x := by dsimp [x];omega
  have nBig : 65536≤n := le_trans (by omega : 65536≤64*(K+65536)) large
  have nx : n≤128*x := by dsimp [x];omega
  have xn : 64*x≤n := by dsimp [x];omega
  have nBig' : (65536:ℝ)≤n := by exact_mod_cast nBig
  have xBig' : (128:ℝ)≤x := by exact_mod_cast xBig
  have nx' : (n:ℝ)≤128*x := by exact_mod_cast nx
  have xn' : 64*(x:ℝ)≤n := by exact_mod_cast xn
  have pn : 0<Real.log (n:ℝ) := Real.log_pos (by linarith)
  have px : 0<Real.log (x:ℝ) := Real.log_pos (by linarith)
  have xge : R≤(x:ℝ) := hK.trans (by exact_mod_cast xK)
  have ux := hR (x:ℝ) xge
  rw [Nat.floor_natCast] at ux
  have ux' := (le_div_iff₀ px).mp ux
  have lx : Real.log 4≤3 := by have h:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4);linarith
  have ux4 : (x.primeCounting:ℝ)*Real.log x≤4*x := by
    nlinarith [mul_le_mul_of_nonneg_right lx (by positivity : 0≤(x:ℝ))]
  have logcomp : Real.log n ≤ 2*Real.log x := by
    have q : (n:ℝ)≤(x:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr xBig') (show 0≤(x:ℝ) by positivity)]
    calc
      _ ≤ Real.log ((x:ℝ)^2) := Real.log_le_log (by linarith) q
      _ = _ := by rw [Real.log_pow];norm_num
  have ux8 : (x.primeCounting:ℝ)*Real.log n≤8*x := by
    nlinarith [mul_le_mul_of_nonneg_left logcomp (by positivity : 0≤(x.primeCounting:ℝ))]
  have logtwo : (1:ℝ)/2≤Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0<(1:ℝ)/2)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith
  have logn : Real.log ((n:ℝ)+1)≤(n:ℝ)/64 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0<((n:ℝ)+1)/128)
    rw [Real.log_div (by positivity) (by norm_num)] at h
    have c := Real.log_le_sub_one_of_pos (by norm_num : 0<(128:ℝ))
    linarith
  have logn' : Real.log (n:ℝ)≤(n:ℝ)/64 :=
    (Real.log_le_log (by linarith) (by linarith : (n:ℝ)≤(n:ℝ)+1)).trans logn
  have lown := (div_le_iff₀ pn).mp (Chebyshev.pi_ge n)
  have low : (n:ℝ)/3≤(n.primeCounting:ℝ)*Real.log n := by
    nlinarith [mul_le_mul_of_nonneg_left logtwo (by positivity : 0≤(n:ℝ))]
  have count : n.primeCounting≤D+x.primeCounting+2 := by dsimp [D];omega
  have count' : (n.primeCounting:ℝ)≤(D:ℝ)+(x.primeCounting:ℝ)+2 := by exact_mod_cast count
  have dlow : (n:ℝ)≤8*((D:ℝ)*Real.log n) := by
    nlinarith [mul_le_mul_of_nonneg_right count' pn.le]
  have finite : (x:ℝ)*D≤2*(a n:ℝ) := by exact_mod_cast prime_power_interval p e x hp
  change (n:ℝ)^2 ≤ 2048*(a n:ℝ)*Real.log n
  calc
    _ = (n:ℝ)*(n:ℝ) := by ring
    _ ≤ (128*(x:ℝ))*(8*((D:ℝ)*Real.log n)) := mul_le_mul nx' dlow (by positivity) (by positivity)
    _ = 1024*((x:ℝ)*D)*Real.log n := by ring
    _ ≤ 2048*(a n:ℝ)*Real.log n := by
      nlinarith [mul_le_mul_of_nonneg_right finite pn.le]

end OMA.CoprimeGreedyBounds


namespace OMA.CoprimeGreedyBounds
open OMA.S_oeis_a083561

/-- At every sufficiently large bound n the observed record envelope contains
a term of size at least n²/(8192 log n). The witness is a power of two. -/
theorem record_envelope_lower : ∃ N : ℕ, ∀ n≥N, ∃ k≤n,
    (n:ℝ)^2 ≤ 8192*(a k:ℝ)*Real.log n := by
  obtain ⟨N,h⟩ := prime_power_logarithmic_lower
  refine ⟨2*N+2,?_⟩
  intro n hn
  let k:=2^(Nat.log 2 n)
  have kn : k≤n := Nat.pow_log_le_self _ (by omega)
  have n2 : n<2*k := by
    have q := Nat.lt_pow_succ_log_self (by decide : 1<2) n
    simpa only [k,pow_succ,Nat.mul_comm] using q
  have Nk : N≤k := by omega
  have pos : 0<k := by dsimp [k];positivity
  have bound := h 2 (Nat.log 2 n) Nat.prime_two Nk
  change (k:ℝ)^2 ≤ 2048*(a k:ℝ)*Real.log k at bound
  refine ⟨k,kn,?_⟩
  have nn : (n:ℝ)≤2*(k:ℝ) := by exact_mod_cast n2.le
  have sq : (n:ℝ)^2≤(2*(k:ℝ))^2 := by gcongr
  have logs : Real.log (k:ℝ)≤Real.log (n:ℝ) :=
    Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast kn)
  nlinarith [mul_le_mul_of_nonneg_left logs (by positivity : 0≤(a k:ℝ))]

end OMA.CoprimeGreedyBounds


namespace OMA.CoprimeGreedyBounds
open OMA.S_oeis_a083561
open OMA.R_oeis_a083561_R1

/-- Each prime power is a strict record also on every subsequence of indices
that are multiples of a fixed positive m. -/
theorem multiple_prime_power_record (m r p e : ℕ) (hm : 0 < m) (hr : 0 < r)
    (hp : p.Prime) (lt : r < p^e) : a (m*r)<a (m*(p^e)) := by
  let s:=m*r
  let n:=m*(p^e)
  have sn : s<n := Nat.mul_lt_mul_of_pos_left lt hm
  have sp : 0 < s := Nat.mul_pos hm hr
  have ms : m∣s := dvd_mul_right _ _
  have cs : m.Coprime (a s) := (term_coprime s sp).coprime_dvd_left ms
  by_cases hd : p∣a s
  · have not1 : s≠1 := by intro eq;rw [eq] at hd;exact hp.not_dvd_one hd
    obtain ⟨k,hk,hks,co,edge⟩ := parent_exists s (by omega)
    have ca : (a s).Coprime (a k) := by rw [edge,Nat.coprime_add_self_left];exact co
    have nd : ¬p∣a k := by
      intro d
      have g := Nat.dvd_gcd hd d
      rw [ca.gcd_eq_one] at g
      exact hp.not_dvd_one g
    have ok : n.Coprime (a k) := Nat.coprime_mul_iff_left.mpr
      ⟨co.coprime_dvd_left ms,(hp.coprime_iff_not_dvd.mpr nd).pow_left e⟩
    have gain := candidate_le n k hk (by omega) ok
    change a s<a n
    omega
  · have ok : n.Coprime (a s) := Nat.coprime_mul_iff_left.mpr
      ⟨cs,(hp.coprime_iff_not_dvd.mpr hd).pow_left e⟩
    have gain := candidate_le n s sp sn ok
    change a s<a n
    omega

private theorem component_le (m r p e : ℕ) (hp : p.Prime) (h : r≤p^e) :
    a (m*r)≤a (m*(p^e)) := by
  by_cases mz : m=0
  · simp [mz]
  by_cases rz : r=0
  · simp [rz,a]
  rcases h.lt_or_eq with lt|eq
  · exact (multiple_prime_power_record m r p e (by omega) (by omega) hp lt).le
  · rw [eq]

private theorem round_product (S : Finset ℕ) (v r : ℕ→ℕ)
    (pr : ∀ p∈S,p.Prime) (round : ∀ p∈S,r p≤p^(v p)) (m : ℕ) :
    a (m*∏ p ∈ S,r p) ≤ a (m*∏ p ∈ S,p^(v p)) := by
  classical
  induction S using Finset.induction_on generalizing m with
  | empty => simp
  | @insert p S fresh ih =>
    specialize ih (fun q hq => pr q (Finset.mem_insert_of_mem hq))
      (fun q hq => round q (Finset.mem_insert_of_mem hq)) (m*r p)
    have step := component_le (m*∏ q ∈ S,q^(v q)) (r p) p (v p)
      (pr p (Finset.mem_insert_self _ _)) (round p (Finset.mem_insert_self _ _))
    rw [Finset.prod_insert fresh,Finset.prod_insert fresh]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using ih.trans
      (show a ((m*r p)*∏ q ∈ S,q^(v q))≤a (m*(p^(v p)*∏ q ∈ S,q^(v q))) by
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using step)

/-- Round each distinct prime-power factor down to a power of two. The
resulting power of two is at most n, its term is no larger than a(n), and
the factor lost in the index is at most 2 raised to the number of primes. -/
theorem rounded_power (n : ℕ) (hn : 0<n) : ∃ j : ℕ,
    2^j≤n ∧ n≤2^n.primeFactors.card*(2^j) ∧ a (2^j)≤a n := by
  let S:=n.primeFactors
  let v:=n.factorization
  let j:=fun p : ℕ => Nat.log 2 (p^(v p))
  let r:=fun p : ℕ => 2^(j p)
  have pr : ∀ p∈S,p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have lo (p : ℕ) (hp : p∈S) : r p≤p^(v p) :=
    Nat.pow_log_le_self _ (pow_pos (pr p hp).pos _).ne'
  have up (p : ℕ) : p^(v p)≤2*r p := by
    have a := Nat.lt_pow_succ_log_self (by decide : 1<2) (p^(v p))
    simpa only [r,j,pow_succ,Nat.mul_comm] using a.le
  have num : n=∏ p ∈ S,p^(v p) := Nat.prod_primeFactors_pow_factorization (by omega)
  have rr : (∏ p ∈ S,r p)=2^(∑ p ∈ S,j p) := Finset.prod_pow_eq_pow_sum S j 2
  have a1 := Finset.prod_le_prod' lo
  have a2 := Finset.prod_le_prod' (fun p (_ : p∈S) => up p)
  have a3 := round_product S v r pr lo 1
  rw [←num,rr] at a1
  rw [←num,Finset.prod_mul_distrib,Finset.prod_const,rr] at a2
  exact ⟨∑ p ∈ S,j p,a1,a2,by simpa only [one_mul,←num,rr] using a3⟩

/-- For every fixed m, (2^ω(n))^m is bounded by an explicit constant times n.
Primes at least 2^m pay for their own factor, and there are at most 2^m
smaller primes. -/
theorem cardinal_power_bound (m n : ℕ) (hn : 0<n) :
    (2^n.primeFactors.card)^m ≤ (2^m)^(2^m)*n := by
  classical
  let S:=n.primeFactors
  let L:=S.filter (fun p => p<2^m)
  let H:=S.filter (fun p => ¬p<2^m)
  have cards : L.card+H.card=S.card := Finset.card_filter_add_card_filter_not (s:=S) (fun p => p<2^m)
  have ls : L⊆Finset.range (2^m) := by
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have lcard : L.card≤2^m := by simpa using Finset.card_le_card ls
  have big : (2^m)^H.card≤∏ p ∈ H,p := by
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    exact Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
  have div := (Finset.prod_dvd_prod_of_subset H S id (Finset.filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd n)
  have bnd : (2^m)^H.card≤n := big.trans (Nat.le_of_dvd hn div)
  have left : (2^m)^L.card≤(2^m)^(2^m) := Nat.pow_le_pow_right (by positivity) lcard
  calc
    _ = (2^m)^S.card := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ = (2^m)^L.card*(2^m)^H.card := by rw [←pow_add,cards]
    _ ≤ _ := Nat.mul_le_mul left bnd

end OMA.CoprimeGreedyBounds


namespace OMA.CoprimeGreedyBounds
open OMA.S_oeis_a083561
open Filter Topology

private def factorLoss (n : ℕ) : ℕ := 2^n.primeFactors.card

/-- Uniform in every sufficiently large n. Rounding the prime-power factors
costs (2^ω(n))² in the quadratic comparison. -/
theorem all_index_lower : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^2 ≤ 2048*(factorLoss n:ℝ)^2*(a n:ℝ)*Real.log n := by
  obtain ⟨N,hN⟩ := prime_power_logarithmic_lower
  apply eventually_atTop.mpr
  refine ⟨256*N^2+2,?_⟩
  intro n hn
  have pos : 0<n := by omega
  obtain ⟨j,kn,loss,term⟩ := rounded_power n pos
  let k:=2^j
  have kp : 0<k := by dsimp [k];positivity
  have fl : (factorLoss n)^2≤256*n := cardinal_power_bound 2 n pos
  have ncap : n≤256*k^2 := by
    have e := Nat.pow_le_pow_left loss 2
    change n^2≤(factorLoss n*k)^2 at e
    rw [mul_pow] at e
    have f := Nat.mul_le_mul_right (k^2) fl
    apply Nat.le_of_mul_le_mul_left (c:=n) _ pos
    nlinarith
  have Nk : N≤k := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h.le 2
    omega
  have bound := hN 2 j Nat.prime_two Nk
  change (k:ℝ)^2 ≤ 2048*(a k:ℝ)*Real.log k at bound
  have logle := Real.log_le_log (by exact_mod_cast kp) (show (k:ℝ)≤n by exact_mod_cast kn)
  have ale : (a k:ℝ)≤a n := by exact_mod_cast term
  have bk : (k:ℝ)^2≤2048*(a n:ℝ)*Real.log n := bound.trans (by
    gcongr)
  have nloss : (n:ℝ)≤(factorLoss n:ℝ)*(k:ℝ) := by exact_mod_cast loss
  calc
    _ ≤ ((factorLoss n:ℝ)*(k:ℝ))^2 := by gcongr
    _ = (factorLoss n:ℝ)^2*(k:ℝ)^2 := by ring
    _ ≤ (factorLoss n:ℝ)^2*(2048*(a n:ℝ)*Real.log n) :=
      mul_le_mul_of_nonneg_left bk (by positivity)
    _ = _ := by ring

private theorem logn_diverges : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem logarithmic_factor_loss :
    Tendsto (fun n : ℕ => Real.log (factorLoss n:ℝ)/Real.log n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨m,hm⟩ := exists_nat_gt (2/ε)
  let C:ℕ:=(2^m)^(2^m)
  filter_upwards [eventually_ge_atTop 2, logn_diverges.eventually_ge_atTop (Real.log (C:ℝ))]
    with n hn hC
  have np : 0<n := by omega
  have flpos : 0<factorLoss n := by unfold factorLoss;positivity
  have cp : 0<C := by dsimp [C];positivity
  have cap : (factorLoss n:ℝ)^m≤(C:ℝ)*n := by exact_mod_cast cardinal_power_bound m n np
  have lg := Real.log_le_log (by positivity) cap
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity)] at lg
  have ln : 0<Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have fee := (div_lt_iff₀ pos).mp hm
  have mp : (0:ℝ) < m := by by_contra! em; nlinarith [mul_nonpos_of_nonpos_of_nonneg em pos.le]
  have lt : 2*Real.log n < (m:ℝ)*ε*Real.log n := mul_lt_mul_of_pos_right fee ln
  have endlt : Real.log (factorLoss n:ℝ) < ε*Real.log n := by
    apply (mul_lt_mul_iff_right₀ mp).mp
    nlinarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Real.log_natCast_nonneg _) ln.le)]
  exact (div_lt_iff₀ ln).mpr endlt

/-- The original conjecture asks for the leading coefficient. Its quadratic
growth exponent is unconditional at every index, including composite indices. -/
theorem growth_exponent_two :
    Tendsto (fun n : ℕ => Real.log (a n:ℝ)/Real.log n) atTop (𝓝 2) := by
  have l0 := logn_diverges.const_div_atTop (Real.log 2048)
  have l1 := logarithmic_factor_loss.const_mul 2
  have l2 : Tendsto (fun n : ℕ => Real.log (Real.log n)/Real.log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp logn_diverges
  have low := (tendsto_const_nhds (x:=(2:ℝ))).sub ((l0.add l1).add l2)
  simp only [mul_zero,add_zero,sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [all_index_lower,eventually_ge_atTop 2] with n bound hn
    have np : 0<n := by omega
    have ap : 0<a n := by
      have c := candidate_le n 1 (by decide) (by omega) (by change n.Coprime 1;simp)
      omega
    have fp : 0<factorLoss n := by unfold factorLoss;positivity
    have ln : 0<Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    have l := Real.log_le_log (by positivity) bound
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
        Real.log_pow] at l
    norm_num1 at l
    field_simp [ln.ne']
    linarith only [l]
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have q := quadratic_upper n
    have aupper : a n≤n^2 := by nlinarith [Nat.mul_le_mul_right n hn]
    have ap : 0<a n := by
      have c := candidate_le n 1 (by decide) (by omega) (by change n.Coprime 1;simp)
      omega
    have cap : (a n:ℝ)≤(n:ℝ)^2 := by exact_mod_cast aupper
    have l := Real.log_le_log (by positivity) cap
    rw [Real.log_pow] at l
    apply (div_le_iff₀ (Real.log_pos (by exact_mod_cast (show 1<n by omega)))).mpr
    simpa using l

end OMA.CoprimeGreedyBounds

