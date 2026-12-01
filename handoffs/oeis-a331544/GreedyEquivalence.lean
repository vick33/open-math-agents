import OMAStatements.S_oeis_a331544
import OMAStatements.S_oeis_a309663

open Finset Filter
open scoped Topology

namespace OMA.PrimeRunComparison

/-- Prefix count of chosen boundaries obeys the path matching recurrence. -/
theorem matching_step (f : ℕ → Prop) [DecidablePred f] (w : ℕ → ℕ)
    (hs : ∀ i, w (i+1)=if f i then w i+1 else 0) (n : ℕ) :
    (∑ j ∈ range (n+2), w j%2) =
     max (∑ j ∈ range (n+1), w j%2) ((∑ j ∈ range n, w j%2)+(if f n then 1 else 0)) := by
  simp only [sum_range_succ,hs n]
  by_cases hh : f n <;> simp [hh]
  omega

/-- Adding forbidden comparisons increases the greedy boundary count by at most
the number added, irrespective of how much the later boundaries move. -/
theorem stability (f g : ℕ → Prop) [DecidablePred f] [DecidablePred g]
    (x y : ℕ → ℕ) (hx : x 0=0) (hy : y 0=0)
    (xs : ∀ i, x (i+1)=if f i then x i+1 else 0)
    (ys : ∀ i, y (i+1)=if g i then y i+1 else 0) (hfg : ∀ i, f i → g i) (N : ℕ) :
    let a := ∑ j ∈ range N, x j%2
    let b := ∑ j ∈ range N, y j%2
    a ≤ b ∧ b ≤ a + ∑ j ∈ range (N-1), if g j ∧ ¬f j then 1 else 0 := by
  let X (s : ℕ) := ∑ j ∈ range s, x j%2
  let Y (s : ℕ) := ∑ j ∈ range s, y j%2
  let E (s : ℕ) := ∑ j ∈ range s, if g j ∧ ¬f j then 1 else 0
  change X N ≤ Y N ∧ Y N ≤ X N + E (N-1)
  have ex (s : ℕ) : E (s+1)=E s+(if g s ∧ ¬f s then 1 else 0) := sum_range_succ _ _
  have em (s : ℕ) : E (s-1) ≤ E s := by
    cases s with
    | zero => rfl
    | succ s => change E s ≤ E (s+1); rw [ex];omega
  induction N using Nat.twoStepInduction with
  | zero => simp [X,Y,E]
  | one => simp [X,Y,E,hx,hy]
  | more n h0 h1 =>
    have xx : X (n+2) = max (X (n+1)) (X n+(if f n then 1 else 0)) := matching_step f x xs n
    have yy : Y (n+2) = max (Y (n+1)) (Y n+(if g n then 1 else 0)) := matching_step g y ys n
    change X (n+2) ≤ Y (n+2) ∧ Y (n+2) ≤ X (n+2) + E (n+1)
    rw [xx,yy,ex]
    change X (n+1) ≤ Y (n+1) ∧ Y (n+1) ≤ X (n+1)+E n at h1
    have hle := em n
    by_cases h : f n
    · have h' := hfg n h
      simp only [h,h',not_true_eq_false,and_false,if_false,if_true,add_zero]
      omega
    · by_cases h' : g n <;> simp [h,h'] <;> omega



/-- Count a monotone sequence of starts. Knowing the counts exactly at every start
suffices to invert a positive asymptotic mean run length. -/
theorem inverse_density (C S : ℕ → ℕ) (hC : Monotone C) (hCS : ∀ k, C (S k)=k)
    (hS : Tendsto S atTop atTop) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun k : ℕ => (S k:ℝ)/k) atTop (𝓝 L) ↔
      Tendsto (fun n : ℕ => (C n:ℝ)/n) atTop (𝓝 L⁻¹) := by
  constructor
  · intro hm
    have hc : Tendsto C atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [eventually_ge_atTop (S b)] with n hn
      simpa [hCS] using hC hn
    have hi : Tendsto (fun k : ℕ => ((k:ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hrp : Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)/k) atTop (𝓝 1) := by
      have hh := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))).add hi
      apply (show Tendsto (fun k : ℕ => (1:ℝ)+(k:ℝ)⁻¹) atTop (𝓝 1) from by simpa using hh).congr'
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hz : (k:ℝ)≠0 := by positivity
      push_cast; field_simp
    have hrm : Tendsto (fun k : ℕ => ((k-1:ℕ):ℝ)/k) atTop (𝓝 1) := by
      have hh := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))).sub hi
      apply (show Tendsto (fun k : ℕ => (1:ℝ)-(k:ℝ)⁻¹) atTop (𝓝 1) from by simpa using hh).congr'
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hz : (k:ℝ)≠0 := by positivity
      rw [Nat.cast_sub hk]; push_cast; field_simp
    have upper : Tendsto (fun k : ℕ => (S (k+1):ℝ)/k) atTop (𝓝 L) := by
      have hh := (hm.comp (tendsto_add_atTop_nat 1)).mul hrp
      apply (show Tendsto (fun k : ℕ => ((S (k+1):ℝ)/(k+1:ℕ))*(((k+1:ℕ):ℝ)/k)) atTop (𝓝 L) from by simpa using hh).congr'
      filter_upwards [eventually_ge_atTop 2] with k hk
      have hkp : ((k+1:ℕ):ℝ)≠0 := by positivity
      field_simp
    have lower : Tendsto (fun k : ℕ => (S (k-1):ℝ)/k) atTop (𝓝 L) := by
      have hh := (hm.comp (tendsto_sub_atTop_nat 1)).mul hrm
      apply (show Tendsto (fun k : ℕ => ((S (k-1):ℝ)/(k-1:ℕ))*(((k-1:ℕ):ℝ)/k)) atTop (𝓝 L) from by simpa using hh).congr'
      filter_upwards [eventually_ge_atTop 2] with k hk
      have hkm : ((k-1:ℕ):ℝ)≠0 := by exact_mod_cast (show k-1≠0 by omega)
      field_simp
    have hab : Tendsto (fun n : ℕ => (n:ℝ)/C n) atTop (𝓝 L) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lower.comp hc) (upper.comp hc)
      · filter_upwards [hc.eventually_ge_atTop 1] with n hn
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (show S (C n-1) ≤ n by
          by_contra! h
          have hh := hC h.le
          rw [hCS] at hh
          omega)
      · apply Eventually.of_forall
        intro n
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (show n ≤ S (C n+1) by
           by_contra! h
           have hh := hC h.le
           rw [hCS] at hh
           omega)
    simpa using hab.inv₀ hL.ne'
  · intro hc
    have hm := (hc.comp hS).inv₀ (inv_ne_zero hL.ne')
    simpa [Function.comp_def,hCS] using hm
open OMA.S_oeis_a331544

theorem weak_next (hd : ∀ i, ∃ j≥i, d (j+1)<d j) (N : ℕ) :
    OMA.S_oeis_a309663.runStart (N+1)=OMA.S_oeis_a309663.runStart N+
      (sInf {k : ℕ | 1≤k ∧ d (OMA.S_oeis_a309663.runStart N+k)<d (OMA.S_oeis_a309663.runStart N+k-1)}+1) := by
  let i := OMA.S_oeis_a309663.runStart N
  let T := {k : ℕ | 1≤k ∧ d (i+k)<d (i+k-1)}
  let U := {j : ℕ | i+2 ≤ j ∧ OMA.S_oeis_a309663.pr j - OMA.S_oeis_a309663.pr (j-1) <
      OMA.S_oeis_a309663.pr (j-1) - OMA.S_oeis_a309663.pr (j-2)}
  change sInf U=i+(sInf T+1)
  have fwd (k) (hk:k∈T) : i+(k+1)∈U := by
    obtain ⟨hpos,hbad⟩ := hk
    refine ⟨by omega,?_⟩
    simpa [d,OMA.S_oeis_a309663.pr,show i+(k+1)-1=i+k by omega,
      show i+(k+1)-2=i+k-1 by omega,show i+k-1+1=i+k by omega,Nat.add_assoc] using hbad
  have inv (j) (hj:j∈U) : j-i-1∈T := by
    obtain ⟨hpos,hbad⟩ := hj
    refine ⟨by omega,?_⟩
    simpa [d,OMA.S_oeis_a309663.pr,show i+(j-i-1)=j-1 by omega,
      show j-1+1=j by omega,show j-1-1=j-2 by omega,show j-2+1=j-1 by omega] using hbad
  obtain ⟨j,hj,hbad⟩ := hd i
  have ht : T.Nonempty := ⟨j+1-i,by omega,by simpa [show i+(j+1-i)=j+1 by omega] using hbad⟩
  have hk := Nat.sInf_mem ht
  have hu : U.Nonempty := ⟨_,fwd _ hk⟩
  have hj' := Nat.sInf_mem hu
  have hg := (show i+2 ≤ sInf U from hj'.1)
  have hl := Nat.sInf_le (fwd _ hk)
  have hh := Nat.sInf_le (inv _ hj')
  omega
/-- At every greedy start the boundary count is exactly the number of completed runs. -/
theorem count_at_starts (R : ℕ → ℕ → Prop) [DecidableRel R]
    (S : ℕ → ℕ) (s0 : S 0=0)
    (snext : ∀ N, S (N+1)=S N+(sInf {k : ℕ | 1≤k ∧ R (d (S N+k)) (d (S N+k-1))}+1))
    (w : ℕ → ℕ) (h0 : w 0=0)
    (hs : ∀ i, w (i+1) = if R (d (i+1)) (d i) then w i+1 else 0)
    (ht : ∀ i, {k : ℕ | 1≤k ∧ R (d (i+k)) (d (i+k-1))}.Nonempty) (N : ℕ) :
    (∑ j ∈ range (S N), w j%2)=N ∧ w (S N)%2=0 := by
  induction N with
  | zero => simp [s0,h0]
  | succ N ih =>
    let i := S N
    let T := {k : ℕ | 1≤k ∧ R (d (i+k)) (d (i+k-1))}
    let k := sInf T
    have hk : k ∈ T := Nat.sInf_mem (ht i)
    obtain ⟨hk1,hbad⟩ := hk
    have hpre (j : ℕ) (hj : j<k) : w (i+j)%2=0 := by
      cases j with
      | zero => simpa [i] using ih.2
      | succ j =>
        rw [←Nat.add_assoc, hs, if_neg]
        intro hb
        have hmem : j+1∈T := ⟨by omega,by simpa [← Nat.add_assoc] using hb⟩
        have := Nat.sInf_le hmem
        change k ≤ j+1 at this
        omega
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    have hlast : w (i+k)%2=1 := by
      have hp := hpre v (by omega)
      have hd : R (d (i+v+1)) (d (i+v)) := by simpa [hv,←Nat.add_assoc] using hbad
      rw [hv, Nat.succ_eq_add_one, ←Nat.add_assoc,hs,if_pos hd];omega
    have hn : w (i+k+1)%2=0 := by
      rw [hs]; split <;> omega
    have hnext : S (N+1)=i+(k+1) := snext N
    rw [hnext,sum_range_add,sum_range_succ,ih.1]
    have hsum : (∑ j ∈ range k, w (i+j)%2)=0 :=
      sum_eq_zero fun j hj => hpre j (mem_range.mp hj)
    rw [hsum,hlast]
    exact ⟨by omega,by simpa only [Nat.add_assoc] using hn⟩

/-- The two OMA mean-run questions have the same answer at every positive target.
Both explicit prime inputs follow from classical prime-gap results. -/
theorem means_equivalent (hd : ∀ i, ∃ j≥i, d (j+1)<d j)
    (htie : Tendsto (fun N : ℕ =>
      ((∑ j ∈ range (N-1), if d (j+1)=d j then 1 else 0 : ℕ) : ℝ)/N)
      atTop (𝓝 0)) {L : ℝ} (hL : 0<L) :
    Tendsto (fun n : ℕ => (start n:ℝ)/n) atTop (𝓝 L) ↔
    Tendsto (fun n : ℕ => (OMA.S_oeis_a309663.runStart n:ℝ)/n) atTop (𝓝 L) := by
  let f (i:ℕ) := d (i+1)<d i
  let g (i:ℕ) := d (i+1)≤d i
  let w (P : ℕ→Prop) [DecidablePred P] : ℕ → ℕ :=
    Nat.rec 0 (fun i a => if P i then a+1 else 0)
  let C (x : ℕ→ℕ) (n:ℕ) := ∑ j ∈ range n, x j%2
  have hm (x : ℕ→ℕ) : Monotone (C x) := by
    exact monotone_nat_of_le_succ (fun i => by simp [C,sum_range_succ])
  have ht (i : ℕ) : {k:ℕ | 1≤k ∧ d (i+k)<d (i+k-1)}.Nonempty := by
    obtain ⟨j,hj,hbad⟩ := hd i
    exact ⟨j+1-i,by omega,by simpa [show i+(j+1-i)=j+1 by omega] using hbad⟩
  have htg (i : ℕ) : {k:ℕ | 1≤k ∧ d (i+k)≤d (i+k-1)}.Nonempty := by
    obtain ⟨j,hj,hbad⟩ := ht i
    exact ⟨j,hj,hbad.le⟩
  have weakC (k : ℕ) : C (w f) (OMA.S_oeis_a309663.runStart k)=k :=
    (count_at_starts (·<·) _ rfl (weak_next hd) (w f) rfl (fun _ => rfl) ht k).1
  have strongC (k : ℕ) : C (w g) (start k)=k :=
    (count_at_starts (·≤·) _ rfl (fun _ => rfl) (w g) rfl (fun _ => rfl) htg k).1
  have grow (S : ℕ→ℕ) (hS : ∀ i, S i<S (i+1)) : Tendsto S atTop atTop :=
    (strictMono_nat_of_lt_succ hS).tendsto_atTop
  have weakGrow : Tendsto OMA.S_oeis_a309663.runStart atTop atTop :=
    grow _ (fun n => by rw [weak_next hd n];omega)
  have strongGrow : Tendsto start atTop atTop :=
    grow _ (fun n => by change start n < start n + (_+1); omega)
  rw [inverse_density _ _ (hm _) strongC strongGrow hL,
      inverse_density _ _ (hm _) weakC weakGrow hL]
  let T (n:ℕ) := ∑ j ∈ range (n-1), if d (j+1)=d j then 1 else 0
  have hb (n:ℕ) : C (w f) n ≤ C (w g) n ∧ C (w g) n ≤ C (w f) n + T n := by
    have H := stability f g (w f) (w g) rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ h => Nat.le_of_lt h) n
    simpa [C,T,f,g,le_antisymm_iff,not_lt] using H
  have hle (n:ℕ) : (C (w f) n : ℝ)/n ≤ (C (w g) n:ℝ)/n :=
    div_le_div_of_nonneg_right (by exact_mod_cast (hb n).1) (by positivity)
  have hup (n:ℕ) : (C (w g) n:ℝ)/n ≤ (C (w f) n:ℝ)/n + (T n:ℝ)/n := by
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (hb n).2) (by positivity)
  constructor
  · intro h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n:ℕ => (C (w g) n:ℝ)/n-(T n:ℝ)/n) atTop (𝓝 L⁻¹) by simpa [T] using h.sub htie) h
      (fun n => by linarith [hup n]) hle
  · intro h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le h
      (show Tendsto (fun n:ℕ => (C (w f) n:ℝ)/n+(T n:ℝ)/n) atTop (𝓝 L⁻¹) by simpa [T] using h.add htie)
      hle hup

theorem targets_equivalent (hd : ∀ i, ∃ j≥i, d (j+1)<d j)
    (htie : Tendsto (fun N : ℕ =>
      ((∑ j ∈ range (N-1), if d (j+1)=d j then 1 else 0 : ℕ) : ℝ)/N)
      atTop (𝓝 0)) : type_of% @OMA.S_oeis_a331544.main ↔ type_of% @OMA.S_oeis_a309663.main :=
  means_equivalent hd htie (Real.exp_pos _)

end OMA.PrimeRunComparison
