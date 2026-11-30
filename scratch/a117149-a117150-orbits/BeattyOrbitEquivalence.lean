import Mathlib
import OMAStatements.S_oeis_a117149
import OMAStatements.S_oeis_a117150

/-!
The greedy implementation of A094077 is a permutation of the positive
integers. This proof works directly with the registered recursive state.
-/

namespace BeattyGreedyPermutation

open OMA.S_oeis_a117149

private noncomputable def leastUnused (S : Finset ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ S}

private theorem leastUnused_spec (S : Finset ℕ) : 0 < leastUnused S ∧ leastUnused S ∉ S := by
  change sInf {m : ℕ | 0 < m ∧ m ∉ S} ∈ {m : ℕ | 0 < m ∧ m ∉ S}
  apply Nat.sInf_mem
  refine ⟨S.sup id+1,Nat.succ_pos _,?_⟩
  intro h
  have hh : S.sup id+1 ≤ S.sup id := Finset.le_sup (f := id) h
  omega

private theorem mem_of_lt_leastUnused {S : Finset ℕ} {m : ℕ}
    (hm : 0 < m) (hlt : m < leastUnused S) : m ∈ S := by
  by_contra hn
  exact hlt.not_ge (Nat.sInf_le (show m ∈ {m : ℕ | 0 < m ∧ m ∉ S} from ⟨hm,hn⟩))

private noncomputable def oddValue (k : ℕ) : ℕ := (st (2*k)).1
private noncomputable def oddSeen (k : ℕ) : Finset ℕ := (st (2*k)).2

private theorem after_even (k : ℕ) :
    st (2*k+1) = (oddValue k+(2*k+2), insert (oddValue k+(2*k+2)) (oddSeen k)) := by
  simp only [st, show (2*k+2)%2=0 by omega, if_true, oddValue, oddSeen]

private theorem after_next_odd (k : ℕ) :
    st (2*(k+1)) =
      (leastUnused (st (2*k+1)).2, insert (leastUnused (st (2*k+1)).2) (st (2*k+1)).2) := by
  rw [show 2*(k+1) = 2*k+1+1 by omega]
  simp only [st, show ¬ (2*k+1+2)%2=0 by omega, if_false, leastUnused]

private theorem odd_bounds (k : ℕ) :
    0 < oddValue k ∧ k+1 ≤ oddValue k ∧
      (∀ m : ℕ, 0 < m → m ≤ oddValue k → m ∈ oddSeen k) ∧
      (∀ m ∈ oddSeen k, m ≤ oddValue k+2*k) := by
  induction k with
  | zero =>
    simp only [oddValue,oddSeen,mul_zero,st,zero_add,add_zero,Finset.mem_singleton]
    refine ⟨by decide,by decide,?_ ,?_⟩
    · intro m hp hle
      omega
    · intro m h
      omega
  | succ k ih =>
    obtain ⟨_,hk1,hfill,hupper⟩ := ih
    let E := oddValue k+(2*k+2)
    let S := insert E (oddSeen k)
    let m := leastUnused S
    have hm := leastUnused_spec S
    have hEven : st (2*k+1) = (E,S) := after_even k
    have hOdd : st (2*(k+1)) = (m,insert m S) := by rw [after_next_odd,hEven]
    have hlt : oddValue k < m := by
      by_contra! h
      exact hm.2 (Finset.mem_insert_of_mem (hfill m hm.1 h))
    simp only [oddValue, oddSeen, hOdd]
    refine ⟨hm.1,by omega,?_,?_⟩
    · intro x hx hxe
      rcases lt_or_eq_of_le hxe with h | rfl
      · exact Finset.mem_insert_of_mem (mem_of_lt_leastUnused hx h)
      · exact Finset.mem_insert_self _ _
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hs
      · omega
      · rcases Finset.mem_insert.mp hs with rfl | ho
        · dsimp [E]
          omega
        · have hh := hupper _ ho
          omega

private theorem state_first_pos (n : ℕ) : 0 < (st n).1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold st
    split
    · change 0 < (st n).1 + (n+2)
      omega
    · exact (leastUnused_spec _).1

private theorem state_first_mem (n : ℕ) : (st n).1 ∈ (st n).2 := by
  cases n
  · simp [st]
  · simp only [st]
    exact Finset.mem_insert_self _ _

private theorem state_seen_mono : Monotone (fun n => (st n).2) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [st]
  exact Finset.subset_insert _ _

private theorem state_seen_iff (n m : ℕ) :
    m ∈ (st n).2 ↔ ∃ k ≤ n, (st k).1=m := by
  induction n with
  | zero => simp [st,eq_comm]
  | succ n ih =>
    rw [show (st (n+1)).2 = insert (st (n+1)).1 (st n).2 from rfl,Finset.mem_insert,ih]
    constructor
    · rintro (he | ⟨k,hk,h⟩)
      · exact ⟨n+1,le_rfl,he.symm⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨k,hk,h⟩
      rcases lt_or_eq_of_le hk with hlt | rfl
      · exact Or.inr ⟨k,by omega,h⟩
      · exact Or.inl h.symm

private theorem next_not_seen (n : ℕ) : (st (n+1)).1 ∉ (st n).2 := by
  by_cases h : (n+2)%2=0
  · obtain ⟨k,rfl⟩ : ∃ k, n=2*k := ⟨n/2,by omega⟩
    rw [after_even]
    intro hh
    have H := (odd_bounds k).2.2.2 _ hh
    omega
  · rw [st]
    simp only [h,if_false]
    exact (leastUnused_spec _).2

private theorem state_first_injective : Function.Injective (fun n => (st n).1) := by
  have hlt {i j : ℕ} (h : i < j) : (st i).1 ≠ (st j).1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le i |>.trans_lt h))
    have hj : (st i).1 ∈ (st k).2 := state_seen_mono (Nat.le_of_lt_succ h) (state_first_mem i)
    intro he
    exact next_not_seen k (he ▸ hj)
  intro i j h
  by_contra hn
  rcases lt_or_gt_of_ne hn with h1 | h2
  · exact hlt h1 h
  · exact hlt h2 h.symm

/-- The registered greedy map is a permutation of the positive naturals. -/
theorem forward_bijOn :
    Set.BijOn A094077 (Set.Ioi 0) (Set.Ioi 0) := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    exact state_first_pos (n-1)
  · intro i hi j hj h
    have he := state_first_injective h
    change (0 : ℕ) < i at hi
    change (0 : ℕ) < j at hj
    omega
  · intro n hn
    change (0 : ℕ) < n at hn
    have hne : n ∈ oddSeen n := by
      have hh := odd_bounds n
      exact hh.2.2.1 _ hn (Nat.le_succ n |>.trans hh.2.1)
    obtain ⟨k,_,hk⟩ := (state_seen_iff (2*n) n).mp hne
    exact ⟨k+1,Nat.succ_pos _,by simpa only [A094077,Nat.add_sub_cancel] using hk⟩

#print axioms forward_bijOn

private theorem list_build_length (n : ℕ) :
    (OMA.S_oeis_a117150.build n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [OMA.S_oeis_a117150.build, OMA.S_oeis_a117150.step]
    split <;> simp [ih]

private theorem append_state (L : List ℕ) (x : ℕ) :
    ((L++[x]).getLastD 0,(L++[x]).toFinset) = (x,insert x L.toFinset) := by
  congr 1
  · simp
  · ext y
    simp

private theorem list_state_agree (n : ℕ) :
    ((OMA.S_oeis_a117150.build n).getLastD 0,
      (OMA.S_oeis_a117150.build n).toFinset) = st n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let L := OMA.S_oeis_a117150.build n
    change (L.getLastD 0,L.toFinset)=st n at ih
    have hlen : L.length+1=n+2 := by rw [show L.length = n+1 from list_build_length n]
    have hlast : L.getLastD 0=(st n).1 := congrArg Prod.fst ih
    have hset : L.toFinset=(st n).2 := congrArg Prod.snd ih
    have hmiss : {v : ℕ | 0<v ∧ v∉L} = {v : ℕ | 0<v ∧ v∉(st n).2} := by
      ext v
      rw [← hset]
      simp only [Set.mem_ofPred_eq,List.mem_toFinset]
    change ((OMA.S_oeis_a117150.step L).getLastD 0,
      (OMA.S_oeis_a117150.step L).toFinset)=st (n+1)
    rw [OMA.S_oeis_a117150.step,hlen,st]
    by_cases h : (n+2)%2=0
    · simp only [h,if_true]
      rw [append_state,hlast,hset]
    · simp only [h,if_false]
      rw [append_state,hmiss,hset]

/-- The two registered greedy implementations assign the same value at every index. -/
theorem forward_retro_map_eq (n : ℕ) :
    OMA.S_oeis_a117150.A094077 n = A094077 n :=
  congrArg Prod.fst (list_state_agree (n-1))

private theorem leastUnused_eq {S : Finset ℕ} {m : ℕ} (hm : 0 < m) (hnew : m ∉ S)
    (hsmall : ∀ i : ℕ, 0 < i → i < m → i ∈ S) : leastUnused S=m := by
  have hu := leastUnused_spec S
  refine le_antisymm (Nat.sInf_le (show m∈{x : ℕ | 0<x ∧ x∉S} from ⟨hm,hnew⟩)) ?_
  by_contra! h
  exact hu.2 (hsmall _ hu.1 h)

private theorem fifth_term : A094077 5=4 := by
  have h2 : leastUnused ({3,1}:Finset ℕ)=2 := by
    refine leastUnused_eq (S := {3,1}) (m := 2) (by decide) (by decide) fun i hi hlt => ?_
    have h : i=1 := by omega
    subst i
    decide
  have h4 : leastUnused ({6,2,3,1}:Finset ℕ)=4 := by
    refine leastUnused_eq (S := {6,2,3,1}) (m := 4) (by decide) (by decide) fun i hi hlt => ?_
    interval_cases i <;> decide
  have hst1 : st 1 = (3,{3,1}) := by simp [st]
  have hst2 : st 2 = (2,{2,3,1}) := by
    change st (2*(0+1))=_
    rw [after_next_odd,show 2*0+1=1 by decide,hst1,h2]
  have hst3 : st 3 = (6,{6,2,3,1}) := by
    change st (2*1+1)=_
    rw [after_even]
    simp [oddValue,oddSeen,hst2]
  change (st (2*(1+1))).1=4
  rw [after_next_odd,show 2*1+1=3 by decide,hst3,h4]

/-- The unique stated predecessor of 4. -/
theorem only_preimage_four (m : ℕ) (hm : A094077 m=4) : m=5 := by
  by_cases hz : m=0
  · subst m
    norm_num [A094077,st] at hm
  · exact forward_bijOn.injOn (Nat.pos_of_ne_zero hz) (by decide) (hm.trans fifth_term.symm)

#print axioms forward_retro_map_eq
#print axioms only_preimage_four

end BeattyGreedyPermutation


/-!
The retrograde trajectory and the forward trajectory of the greedy map
through 4 have the same periods once the map's positive-domain
bijection is established. The forward trajectory is A117149.
-/

namespace OMA.R_oeis_a117150_R1

open OMA.S_oeis_a117150

/-- The greedy map is a permutation of the positive integers. -/
def H1 : Prop := Set.BijOn A094077 (Set.Ioi 0) (Set.Ioi 0)

/-- The forward trajectory through 4 has no positive period. -/
def H2 : Prop :=
  ¬ ∃ p : ℕ, 0 < p ∧ ∀ n : ℕ, A094077^[n+p] 4 = A094077^[n] 4

private theorem inverse_period {α : Type} (e : α ≃ α) (x : α) (p : ℕ)
    (h : ∀ n : ℕ, ((e : α → α)^[n+p]) x = ((e : α → α)^[n]) x) :
    ∀ n : ℕ, ((e.symm : α → α)^[n+p]) x = ((e.symm : α → α)^[n]) x := by
  have hp : ((e : α → α)^[p]) x = x := by simpa using h 0
  have hinv : Function.LeftInverse (e.symm : α → α) (e : α → α) := e.symm_apply_apply
  have he : ((e.symm : α → α)^[p]) x = x := by
    calc
      _ = ((e.symm : α → α)^[p]) (((e : α → α)^[p]) x) := congrArg _ hp.symm
      _ = _ := hinv.iterate p x
  intro n
  rw [Function.iterate_add_apply,he]

/-- A positive-domain bijection equates each period of the forward and retrograde trajectories. -/
theorem period_iff (hB : H1) (p : ℕ) :
    (∀ n : ℕ, A094077^[n+p] 4 = A094077^[n] 4) ↔
      (∀ n : ℕ, a (n+p) = a n) := by
  let P := {n : ℕ // n ∈ Set.Ioi 0}
  let f : P → P := fun u => ⟨A094077 u.val, hB.mapsTo u.property⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro u v huv
      exact Subtype.ext (hB.injOn u.property v.property (congrArg Subtype.val huv))
    · intro v
      obtain ⟨k,hk,hkv⟩ := hB.surjOn v.property
      exact ⟨⟨k,hk⟩,Subtype.ext hkv⟩
  let e := Equiv.ofBijective f hbij
  let x : P := ⟨4,by decide⟩
  have he (u : P) : (e u).val = A094077 u.val := rfl
  have hinv (u : P) : A094077 (e.symm u).val = u.val := by rw [← he,e.apply_symm_apply]
  have hstep (u : P) :
      sInf {k : ℕ | 0 < k ∧ A094077 k = u.val} = (e.symm u).val := by
    have H : {k : ℕ | 0 < k ∧ A094077 k = u.val} = {(e.symm u).val} := by
      ext k
      simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff]
      constructor
      · intro hk
        exact hB.injOn hk.1 (e.symm u).property (hk.2.trans (hinv u).symm)
      · rintro rfl
        exact ⟨(e.symm u).property,hinv u⟩
    rw [H,csInf_singleton]
  have hforward (n : ℕ) : A094077^[n] 4 = (((e : P → P)^[n]) x).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,he]
  have hretro (n : ℕ) : a n = (((e.symm : P → P)^[n]) x).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change sInf {k : ℕ | 0 < k ∧ A094077 k = a n} = _
      rw [ih,Function.iterate_succ_apply',hstep]
  simp only [hforward,hretro,← Subtype.ext_iff]
  exact ⟨inverse_period e x p, inverse_period e.symm x p⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117150.main := by
  intro hb hp ⟨p,hp0,hperiod⟩
  exact hp ⟨p,hp0,(period_iff hb p).mpr hperiod⟩

end OMA.R_oeis_a117150_R1

namespace BeattyOrbitExact

open BeattyGreedyPermutation

theorem retro_positive_bijection : OMA.R_oeis_a117150_R1.H1 := by
  unfold OMA.R_oeis_a117150_R1.H1
  rw [funext forward_retro_map_eq]
  exact forward_bijOn

theorem exact_forward_preimage : ∀ m : ℕ, OMA.S_oeis_a117149.A094077 m = 4 → m = 5 :=
  only_preimage_four

private theorem forward_trajectory_as_iterate (n : ℕ) :
    OMA.S_oeis_a117149.traj n = OMA.S_oeis_a117149.A094077^[n] 4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change OMA.S_oeis_a117149.A094077 (OMA.S_oeis_a117149.traj n) = _
    rw [ih,Function.iterate_succ_apply']

/-- The registered forward and backward trajectories have exactly the same periods. -/
theorem registered_periods_iff (p : ℕ) :
    (∀ n : ℕ, OMA.S_oeis_a117149.traj (n+p) = OMA.S_oeis_a117149.traj n) ↔
      (∀ n : ℕ, OMA.S_oeis_a117150.a (n+p) = OMA.S_oeis_a117150.a n) := by
  have H := OMA.R_oeis_a117150_R1.period_iff retro_positive_bijection p
  rw [funext forward_retro_map_eq] at H
  simpa only [← forward_trajectory_as_iterate] using H

/-- The two conjectures as registered are logically equivalent. -/
theorem registered_conjectures_iff :
    (type_of% @OMA.S_oeis_a117149.main) ↔ (type_of% @OMA.S_oeis_a117150.main) := by
  constructor
  · intro h ⟨p,hp,hper⟩
    exact h ⟨p,hp,(registered_periods_iff p).mpr hper⟩
  · intro h ⟨p,hp,hper⟩
    exact h ⟨p,hp,(registered_periods_iff p).mp hper⟩

#print axioms retro_positive_bijection
#print axioms exact_forward_preimage
#print axioms registered_periods_iff
#print axioms registered_conjectures_iff

end BeattyOrbitExact
