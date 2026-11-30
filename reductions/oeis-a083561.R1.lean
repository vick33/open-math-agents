import OMAStatements.S_oeis_a083561

/-!
# A083561 and the greedy recurrence with only the primes 2 and 3 tested

The model has six exact quadratic formulas. Its true maximizing-predecessor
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

