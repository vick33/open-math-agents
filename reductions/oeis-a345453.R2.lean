import OMAStatements.S_oeis_a345453

/-!
# Endpoint height and optimal sorting times for A345453

For every n ≥ 3 the possible sorting durations are exactly 0 through n−2.
For n ≥ 5 the last three entries strictly decrease. In particular
T(n,n−3) ≥ T(n,n−2) + T(n−1,n−3).
The last nonzero column is attained by explicitly iterating four singleton
predecessors. Padding by fixed letters provides all shorter durations.

This reduction separates superlevel sets by their height, an alternative
to the index cutoff of PR #161775. H1 asks whether levels below the final
positive height are reached permanently on the interior. H2 asks whether
superlevel sets above it are intervals. Both conditions are necessary,
and the endpoint theorems make them sufficient.

The initial rotation and reconstruction lemmas are due to @jh005479-sudo
in PR #161775. Original sorting rule and last-column zero: OEIS A345453
by Olivier Gérard. Construction, strict tail, and reduction: @vick33.
-/

namespace OptimistEndpoint
open OMA.S_oeis_a345453

private def positions {n : ℕ} (p : Fin n → Fin n) := (List.finRange n).filter fun i => p i != i

theorem mem_positions {n : ℕ} {p : Fin n → Fin n} {i : Fin n} : i ∈ positions p ↔ p i≠i := by
  simp [positions]

theorem positions_nodup {n : ℕ} (p : Fin n → Fin n) : (positions p).Nodup :=
  (List.nodup_finRange n).filter _

theorem reverse_index (i s L : ℕ) (hi : i<L) (hs : s≤L) : ((i+s)%L+L-s)%L=i := by
  by_cases h : i+s<L
  · rw [Nat.mod_eq_of_lt h]; have he : i+s+L-s=i+L := by omega
    simp [he,Nat.mod_eq_of_lt hi]
  · rw [Nat.mod_eq_sub_mod (show L ≤ i + s by omega),Nat.mod_eq_of_lt (show i + s - L < L by omega)]
    have he : i+s-L+L-s=i := by omega
    simpa only [he,Nat.mod_eq_of_lt hi]

theorem rotated_read {n : ℕ} (p : Fin n → Fin n) (first : Fin n)
    (hf : (positions p).head?=some first) (i : Fin (positions p).length) :
    let A := positions p
    let s := A.idxOf (p first)
    let j : Fin A.length := ⟨(i.val+s)%A.length,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    step p (A.get j) = p (A.get i) := by
  dsimp only
  let A := positions p
  let s := A.idxOf (p first)
  have hs : s≤A.length := List.idxOf_le_length
  have pos : 0<A.length := Nat.zero_lt_of_lt i.isLt
  let j : Fin A.length := ⟨(i.val+s)%A.length,Nat.mod_lt _ pos⟩
  change step p (A.get j) = p (A.get i)
  have ne : p (A.get j)≠A.get j := mem_positions.mp (List.get_mem _ _)
  change (match A.head? with
    | none => p
    | some b => fun u => if p u=u then u else (A.map p).getD ((A.idxOf u+A.length-A.idxOf (p b))%A.length) (p u))
      (A.get j) = _
  change A.head?=some first at hf
  rw [hf]
  simp only [if_neg ne]
  have idx : A.idxOf (A.get j)=j.val := List.get_idxOf (positions_nodup p) j
  rw [idx,show (j.val+A.length-A.idxOf (p first))%A.length=i.val from reverse_index _ _ _ i.isLt hs]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact i.isLt),List.getElem_map]
  rfl

end OptimistEndpoint

namespace OptimistEndpoint
open OMA.S_oeis_a345453

theorem read_in_list {n : ℕ} (p : Fin n → Fin n) (A : List (Fin n))
    (hA : positions p=A) (first pivot : Fin n) (hf : A.head?=some first)
    (hp : p first=pivot) (i : Fin A.length) :
    let j : Fin A.length := ⟨(i.val+A.idxOf pivot)%A.length,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    step p (A.get j)=p (A.get i) := by
  subst A; subst pivot; exact rotated_read p first hf i

theorem recover_step {n : ℕ} {p q : Fin n → Fin n}
    (act : positions p=positions q)
    (pivot : ∀ first, (positions p).head?=some first → p first=q first)
    (next : step p=step q) : p=q := by
  funext i
  by_cases hi : p i=i
  · have hq : q i=i := by
      by_contra hn
      have mem := mem_positions.mpr hn
      rw [←act] at mem
      exact (mem_positions.mp mem) hi
    exact hi.trans hq.symm
  let A := positions p
  have hA : i∈A := mem_positions.mpr hi
  have nonempty : A≠[] := by intro hem; simpa [hem] using hA
  let first := A.head nonempty
  have hf : A.head?=some first := List.head?_eq_some_head nonempty
  let j : Fin A.length := ⟨A.idxOf i,List.idxOf_lt_length_iff.mpr hA⟩
  have h1 := read_in_list p A rfl first (p first) hf rfl j
  have h2 := read_in_list q A act.symm first (p first) hf (pivot first hf).symm j
  have index : A.get j=i := List.idxOf_get j.isLt
  rw [next] at h1
  simpa only [index] using h1.symm.trans h2

end OptimistEndpoint

namespace OptimistEndpoint
open OMA.S_oeis_a345453

theorem stays_fixed {n : ℕ} {p : Fin n → Fin n} (a : Fin n) (ha : p a=a) : step p a=a := by
  cases hh : ((List.finRange n).filter fun i => p i != i).head? <;> simp [step,hh,ha]

theorem step_surjective {n : ℕ} {p : Fin n → Fin n} (hp : Function.Surjective p) :
    Function.Surjective (step p) := by
  intro y
  obtain ⟨i,rfl⟩ := hp y
  by_cases hi : p i=i
  · exact ⟨i,(stays_fixed i hi).trans hi.symm⟩
  let A := positions p
  have mem : i∈A := mem_positions.mpr hi
  have ne : A≠[] := by intro he; simp [he] at mem
  let f := A.head ne
  let j : Fin A.length := ⟨A.idxOf i,List.idxOf_lt_length_iff.mpr mem⟩
  have h := read_in_list p A rfl f (p f) (List.head?_eq_some_head ne) rfl j
  exact ⟨_,by simpa only [show A.get j=i from List.idxOf_get j.isLt] using h⟩

theorem new_pivot_fixed {n : ℕ} {p : Fin n → Fin n} (hp : Function.Injective p)
    (f : Fin n) (hf : (positions p).head?=some f) : p (p f)≠p f ∧ step p (p f)=p f := by
  let A := positions p
  have hm : f∈A := List.mem_of_mem_head? hf
  have hdiff : p f≠f := mem_positions.mp hm
  have moved : p (p f)≠p f := fun eq => hdiff (hp eq)
  have mem : p f ∈ A := mem_positions.mpr moved
  have pos : 0<A.length := List.length_pos_of_mem mem
  let i : Fin A.length := ⟨0,pos⟩
  have head0 {α : Type} (xs : List α) (a : α) (l : 0<xs.length) (h : xs.head?=some a) :
      xs.get ⟨0,l⟩=a := by cases xs <;> simp_all
  have at0 : A.get i=f := head0 A f pos hf
  have h := read_in_list p A rfl f (p f) hf rfl i
  have lt := List.idxOf_lt_length_iff.mpr mem
  have j : (i.val+A.idxOf (p f))%A.length=A.idxOf (p f) := by simp [i,Nat.mod_eq_of_lt lt]
  let k : Fin A.length := ⟨(i.val+A.idxOf (p f))%A.length,Nat.mod_lt _ pos⟩
  have eqk : k=⟨A.idxOf (p f),lt⟩ := Fin.ext j
  change step p (A.get k)=p (A.get i) at h
  rw [eqk,List.idxOf_get lt,at0] at h
  exact ⟨moved,h⟩

end OptimistEndpoint
namespace OptimistEndpoint
open OMA.S_oeis_a345453

theorem mem_image_positions {n : ℕ} (f : Fin n → Fin n) (hin : Function.Injective f)
    {i : Fin n} (hi : i ∈ positions f) : f i ∈ positions f :=
  mem_positions.mpr fun e => mem_positions.mp hi (hin e)

theorem step_small {n : ℕ} (f : Fin n → Fin n) (hin : Function.Injective f)
    (hs : (positions f).length ≤ 3) : step f = id := by
  funext i
  by_cases hi : f i = i
  · exact stays_fixed i hi
  have hm := mem_positions.mpr hi
  have image := @mem_image_positions n f hin
  have nofix := @mem_positions n f
  have nd := positions_nodup f
  change (match (positions f).head? with
    | none => f
    | some first => fun u => if f u=u then u else ((positions f).map f).getD
      (((positions f).idxOf u+(positions f).length-(positions f).idxOf (f first))%(positions f).length) (f u)) i = i
  generalize he : positions f = L at hs hm image nofix nd ⊢
  cases L with
  | nil => simp at hm
  | cons a t =>
    cases t with
    | nil =>
      have hfa := @image a (by simp)
      have hna := (@nofix a).mp (by simp)
      simp_all
    | cons b t =>
      cases t with
      | nil =>
        have hab : a ≠ b := by simpa using nd
        have hfa := @image a (by simp)
        have hfb := @image b (by simp)
        have hna := (@nofix a).mp (by simp)
        have hnb := (@nofix b).mp (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfa hfb hm
        have ea : f a=b := hfa.resolve_left hna
        have eb : f b=a := hfb.resolve_right hnb
        rcases hm with rfl | rfl <;> simp [ea,eb,hab,Ne.symm hab,List.idxOf_cons,List.getD]
      | cons c t =>
        cases t with
        | cons d t => simp at hs; omega
        | nil =>
          have hab : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
          have hac : a ≠ c := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
          have hbc : b ≠ c := by simpa using (List.nodup_cons.mp nd).2
          have hfa := @image a (by simp)
          have hfb := @image b (by simp)
          have hfc := @image c (by simp)
          have hna := (@nofix a).mp (by simp)
          have hnb := (@nofix b).mp (by simp)
          have hnc := (@nofix c).mp (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hfa hfb hfc hm
          have cases3 : (f a=b ∧ f b=c ∧ f c=a) ∨ (f a=c ∧ f b=a ∧ f c=b) := by
            grind [Function.Injective]
          rcases cases3 with ⟨ea,eb,ec⟩ | ⟨ea,eb,ec⟩ <;>
            rcases hm with rfl | rfl | rfl <;>
              simp [ea,eb,ec,hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc,List.idxOf_cons,List.getD]

end OptimistEndpoint

namespace OptimistEndpoint
open OMA.S_oeis_a345453
private def support {n : ℕ} (f : Fin n → Fin n) : Finset (Fin n) := (positions f).toFinset
theorem mem_support {n : ℕ} {f : Fin n → Fin n} {i : Fin n} :
    i ∈ support f ↔ f i ≠ i := by simp [support,mem_positions]

theorem support_drop {n : ℕ} (f : Fin n → Fin n) (inj : Function.Injective f) (hn : f ≠ id) :
    support (step f) ⊂ support f := by
  have act : positions f ≠ [] := by
    intro h; apply hn; funext i; by_contra e
    simpa [h] using (mem_positions.mpr e : i ∈ positions f)
  let a := (positions f).head act
  have hp := new_pivot_fixed inj a (List.head?_eq_some_head act)
  apply (Finset.ssubset_iff_of_subset _).mpr
  · exact ⟨f a,mem_support.mpr hp.1,fun h => mem_support.mp h hp.2⟩
  · exact fun i h => mem_support.mpr fun e => mem_support.mp h (stays_fixed i e)

private abbrev First {n : ℕ} (f : Fin n → Fin n) (k : ℕ) :=
  IsLeast {j : ℕ | (step^[j]) f = id} k

theorem next_first {n k : ℕ} {f : Fin n → Fin n} (h : First f (k+1)) :
    First (step f) k := by
  refine ⟨?_,?_⟩
  · exact (Function.iterate_succ_apply step k f).symm.trans h.1
  · intro j hj
    have leq := h.2 (show (step^[j+1]) f = id from
      (Function.iterate_succ_apply step j f).trans hj)
    omega

theorem support_bound {n : ℕ} (k : ℕ) (f : Fin n → Fin n)
    (bij : Function.Bijective f) (h : First f k) (hk : 2 ≤ k) :
    k+2 ≤ (support f).card := by
  induction k generalizing f with
  | zero => omega
  | succ k ih =>
    have hn : f ≠ id := by
      intro he
      have := h.2 (show (step^[0]) f = id from he)
      omega
    by_cases small : k < 2
    · have hlong : ¬ (positions f).length ≤ 3 := by
        intro hlen
        have h1 := step_small f bij.1 hlen
        have z := h.2 (show (step^[1]) f = id by simpa using h1)
        omega
      have eqc : (support f).card = (positions f).length :=
        List.toFinset_card_of_nodup (positions_nodup f)
      omega
    · have sur := step_surjective bij.2
      have t := ih (step f) ⟨Finite.injective_iff_surjective.mpr sur,sur⟩ (next_first h) (by omega)
      have hd := Finset.card_lt_card (support_drop f bij.1 hn)
      omega

theorem vanishing {n k : ℕ} (hk : 2 ≤ k) (hkn : n < k+2) :
    count n k = 0 := by
  classical
  unfold count
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  intro hp
  have hl := support_bound k _ p.bijective hp hk
  have hu : (support (p : Fin n → Fin n)).card ≤ n := by simpa using Finset.card_le_univ (support (p : Fin n → Fin n))
  omega

end OptimistEndpoint

namespace OptimistEndpoint
open OMA.S_oeis_a345453

theorem full_positions {k : ℕ} (f : Fin (k+3) → Fin (k+3))
    (hf : Function.Bijective f) (h : First f (k+1)) (hk : 2 ≤ k) :
    positions f = List.finRange (k+3) := by
  have large := support_bound (k+1) f hf h (by omega)
  have lim : (support f).card ≤ k+3 := by simpa using Finset.card_le_univ (support f)
  have full : support f = Finset.univ := Finset.eq_univ_of_card _ (by simpa using (show (support f).card = k+3 by omega))
  apply List.filter_eq_self.mpr
  intro i _
  have mem : i ∈ support f := full ▸ Finset.mem_univ i
  simpa using mem_support.mp mem

theorem unique_end_fixed {k : ℕ} (q : Fin (k+3) → Fin (k+3))
    (hq : Function.Bijective q) (h : First q k) (hk : 2 ≤ k)
    {a b : Fin (k+3)} (ha : q a=a) (hb : q b=b) : a=b := by
  have large := support_bound k q hq h hk
  have lim : (support q)ᶜ.card ≤ 1 := by rw [Finset.card_compl, Fintype.card_fin]; omega
  apply Finset.card_le_one.mp lim a (Finset.mem_compl.mpr fun t => mem_support.mp t ha)
    b (Finset.mem_compl.mpr fun t => mem_support.mp t hb)

theorem extreme_injection {k : ℕ} {f g : Fin (k+3) → Fin (k+3)}
    (hf : Function.Bijective f) (hg : Function.Bijective g) (ht : First f (k+1))
    (hu : First g (k+1)) (hk : 2 ≤ k) (eq : step f=step g) : f=g := by
  have act := (full_positions f hf ht hk).trans (full_positions g hg hu hk).symm
  apply recover_step act _ eq
  intro a ha
  have h1 := (new_pivot_fixed hf.1 a ha).2
  have h2 := (new_pivot_fixed hg.1 a (act ▸ ha)).2
  rw [←eq] at h2
  have sur := step_surjective hf.2
  exact unique_end_fixed _ ⟨Finite.injective_iff_surjective.mpr sur,sur⟩ (next_first ht) hk h1 h2

private abbrev Level (n k : ℕ) := {p : Equiv.Perm (Fin n) // First (p : Fin n → Fin n) k}

private theorem level_card (n k : ℕ) : Fintype.card (Level n k) = count n k := by
  classical
  unfold Level count
  rw [Fintype.card_subtype]

/-- Every row of length at least five is decreasing weakly at the
penultimate comparison with potentially nonzero upper endpoint. -/
theorem late_slope (k : ℕ) (hk : 2 ≤ k) : count (k+3) (k+1) ≤ count (k+3) k := by
  classical
  let next (p : Level (k+3) (k+1)) : Level (k+3) k :=
    let sur := step_surjective p.val.surjective
    ⟨Equiv.ofBijective (step (p.val : Fin (k+3) → Fin (k+3))) ⟨Finite.injective_iff_surjective.mpr sur,sur⟩,
      next_first p.property⟩
  rw [←level_card,←level_card]
  apply Fintype.card_le_of_injective next
  intro p q eq
  have he : step (p.val : Fin (k+3) → Fin (k+3)) = step (q.val : Fin (k+3) → Fin (k+3)) :=
    congrArg (fun (v : Level (k+3) k) => (v.val : Fin (k+3) → Fin (k+3))) eq
  apply Subtype.ext
  exact Equiv.Perm.ext (congrFun (extreme_injection p.val.bijective q.val.bijective p.property q.property hk he))

end OptimistEndpoint

/-! A cycle of four singleton predecessor insertions for the optimist sort.
Coordinates are the zero-based position and its letter. -/
namespace OptimistWitness

private def position (m a i : ℤ) := if i < a then i + m + 1 - a else i + 1 - a
private def letter (a v : ℤ) := if v < a then v else v+1

private def i1 (m i : ℤ) := if i < 2 then i+m-1 else i-1
private def i2 (i : ℤ) := if i < 2 then i+1 else i+2
private def i3 (m i : ℤ) := if i=m-1 then 1 else if i<2 then i+3 else i+4
private def i4 (m i : ℤ) := if i=m-1 then i+3 else if i<2 then i+1 else i+2
private def v1 (v : ℤ) := if v < 2 then v else v+1
private def v2 (m v : ℤ) := if m-2 ≤ v then v+2 else v1 v
private def v3 (m v : ℤ) := if v=m-1 then v+3 else v2 m v
private def v4 (m v : ℤ) := if v=m-1 then v+4 else if m-2 ≤ v then v+3 else if v<2 then v else v+2

theorem block_coordinates (m i v : ℤ) (hm : 10 ≤ m) (hi : 0 ≤ i ∧ i < m) (hv : 0 ≤ v ∧ v < m) :
    position m 2 i=i1 m i ∧ letter 2 v=v1 v ∧
    position (m+1) (m-1) (i1 m i)=i2 i ∧ letter (m-1) (v1 v)=v2 m v ∧
    position (m+2) (m+1) (i2 i)=i3 m i ∧ letter (m+1) (v2 m v)=v3 m v ∧
    position (m+3) 3 (i3 m i)=i4 m i ∧ letter 3 (v3 m v)=v4 m v := by
  repeat' constructor
  all_goals simp only [position,letter,i1,i2,i3,i4,v1,v2,v3,v4] <;> split_ifs <;> omega

/-- Position and letter after t completed blocks following the birth of the point. -/
private def I (u i t : ℤ) :=
  if t=0 then i else if i=0 then (if t=1 then 1 else 2*t-2) else
  if i=1 then 2*t else if i=u-1 then i+2*t+1 else i+2*t
private def V (u v t : ℤ) :=
  if t=0 then v else if v<2 then v else if v=u-1 then v+4*t else
  if v=u-2 then v+2*t+1 else v+2*t

theorem iterate_block (u i v t : ℤ) (hu : 10 ≤ u) (ht : 0 ≤ t)
    (hi : 0 ≤ i ∧ i < u) (hv : 0 ≤ v ∧ v < u) :
    i4 (u+4*t) (I u i t)=I u i (t+1) ∧ v4 (u+4*t) (V u v t)=V u v (t+1) := by
  constructor
  · unfold i4 I
    split_ifs <;> omega
  · unfold v4 V
    split_ifs <;> omega

private def Safe (m i v : ℤ) :=
  i ≠ v ∧ i1 m i ≠ v1 v ∧ i2 i ≠ v2 m v ∧ i3 m i ≠ v3 m v

private def Born (u i v : ℤ) :=
  (i=0 ∧ v=3) ∨ (i=3 ∧ v=2) ∨ (i=u-3 ∧ v=u-2) ∨ (i=u-1 ∧ v=u-4)

private def Seed (i v : ℤ) :=
  (i=0 ∧ v=5) ∨ (i=1 ∧ v=7) ∨ (i=2 ∧ v=4) ∨ (i=3 ∧ v=2) ∨
  (i=4 ∧ v=0) ∨ (i=5 ∧ v=9) ∨ (i=6 ∧ v=3) ∨ (i=7 ∧ v=6) ∨
  (i=8 ∧ v=1) ∨ (i=9 ∧ v=8)

set_option maxHeartbeats 2000000 in
theorem seed_safe (t i v : ℤ) (ht : 0 ≤ t) (h : Seed i v) :
    Safe (10+4*t) (I 10 i t) (V 10 v t) := by
  unfold Seed at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals by_cases small : t ≤ 6
  all_goals first | (interval_cases t <;> decide) | (simp (disch := omega) [Safe,I,V,i1,i2,i3,v1,v2,v3] <;> omega)


set_option maxHeartbeats 2000000 in
theorem born_safe (u t i v : ℤ) (hu : 14 ≤ u) (ht : 0 ≤ t) (h : Born u i v) :
    Safe (u+4*t) (I u i t) (V u v t) := by
  unfold Born at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals unfold Safe
  all_goals repeat' constructor
  all_goals simp only [I,V,i1,i2,i3,v1,v2,v3] <;> split_ifs <;> omega

end OptimistWitness
namespace OptimistLift
open OptimistEndpoint OMA.S_oeis_a345453
private def lift {m : ℕ} (a : Fin (m+1)) (f : Fin m → Fin m) : Fin (m+1) → Fin (m+1) :=
  Fin.insertNth a a (fun i => a.succAbove (f i))

@[simp] theorem lift_self {m : ℕ} (a : Fin (m+1)) (f : Fin m → Fin m) : lift a f a=a :=
  Fin.insertNth_apply_same _ _ _
@[simp] theorem lift_old {m : ℕ} (a : Fin (m+1)) (f : Fin m → Fin m) (i : Fin m) :
    lift a f (a.succAbove i)=a.succAbove (f i) := Fin.insertNth_apply_succAbove _ _ _ _

theorem positions_lift {m : ℕ} (a : Fin (m+1)) (f : Fin m → Fin m) :
    positions (lift a f)=(positions f).map a.succAbove := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact (List.pairwise_lt_finRange _).filter _
  · apply List.pairwise_map.mpr
    exact ((List.pairwise_lt_finRange m).filter _).imp (fun h => Fin.strictMono_succAbove a h)
  · intro j
    refine Fin.succAboveCases a ?_ (fun u => ?_) j
    · simp [mem_positions,Fin.succAbove_ne]
    · have inj := (Fin.strictMono_succAbove a).injective
      simp only [mem_positions,lift_old,inj.eq_iff,List.mem_map]
      constructor
      · intro h; exact ⟨u,fun eq => h (congrArg _ eq),rfl⟩
      · rintro ⟨x,h,he⟩
        subst x
        exact fun e => h (inj e)

theorem map_index {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α → β) (inj : Function.Injective e)
    (L : List α) (x : α) : (L.map e).idxOf (e x)=L.idxOf x := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    by_cases h : x=y
    · subst y; simp
    · simp [List.idxOf_cons, h,Ne.symm h,inj.eq_iff,ih]

theorem step_formula {n : ℕ} (f : Fin n → Fin n) (i : Fin n) : step f i =
    (match (positions f).head? with
    | none => f
    | some b => fun u => if f u=u then u else ((positions f).map f).getD
      (((positions f).idxOf u+(positions f).length-(positions f).idxOf (f b))%(positions f).length) (f u)) i := by
  rfl

theorem step_lift {m : ℕ} (a : Fin (m+1)) (f : Fin m → Fin m) :
    step (lift a f)=lift a (step f) := by
  funext j
  refine Fin.succAboveCases a ?_ (fun u => ?_) j
  · rw [lift_self,stays_fixed _ (lift_self a f)]
  · rw [lift_old]
    rw [step_formula,step_formula,positions_lift]
    have eqL : ((positions f).map a.succAbove).map (lift a f) = ((positions f).map f).map a.succAbove := by
      simp [List.map_map,Function.comp_def]
    rw [eqL,List.head?_map]
    cases hd : (positions f).head? with
    | none => simp
    | some b =>
      have inj := (Fin.strictMono_succAbove a).injective
      by_cases he : f u=u
      · simp [he,inj.eq_iff]
      · simp [he,inj.eq_iff,map_index _ inj]
        generalize (positions f)[(List.idxOf u (positions f)+(positions f).length-List.idxOf (f b) (positions f))%(positions f).length]? = z
        cases z <;> rfl

theorem iter_lift {m : ℕ} (a : Fin (m+1)) (f : Fin m → Fin m) (k : ℕ) :
    (step^[k]) (lift a f)=lift a ((step^[k]) f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply,step_lift,ih]

theorem first_lift {m k : ℕ} (a : Fin (m+1)) {f : Fin m → Fin m} (h : First f k) :
    First (lift a f) k := by
  have eqiff (j : ℕ) : (step^[j]) (lift a f)=id ↔ (step^[j]) f=id := by
    rw [iter_lift]
    constructor
    · intro he; funext u
      apply (Fin.strictMono_succAbove a).injective
      exact (lift_old _ _ u).symm.trans (congrFun he _)
    · intro he; rw [he]; funext z
      exact Fin.succAboveCases a (lift_self _ _) (fun u => lift_old _ _ u) z
  exact ⟨(eqiff k).mpr h.1,fun j hj => h.2 ((eqiff j).mp hj)⟩

end OptimistLift
namespace OptimistBack
open OptimistEndpoint OptimistLift OMA.S_oeis_a345453

private def back {m : ℕ} (a : Fin (m+1)) (f : Fin m → Fin m) (i : Fin (m+1)) := lift a f (i+a)

@[simp] theorem back_zero {m : ℕ} (a : Fin (m+1)) (f : Fin m → Fin m) : back a f 0 = a := by
  simp [back]

theorem back_bij {m : ℕ} (a : Fin (m+1)) {f : Fin m → Fin m} (hf : Function.Bijective f) :
    Function.Bijective (back a f) := by
  have sur : Function.Surjective (lift a f) := by
    intro z
    refine Fin.succAboveCases a ⟨a,lift_self a f⟩ (fun u => ?_) z
    obtain ⟨v,hv⟩ := hf.2 u
    exact ⟨a.succAbove v,by simp [hv]⟩
  exact (show Function.Bijective (lift a f) from ⟨Finite.injective_iff_surjective.mpr sur,sur⟩).comp
    (Equiv.addRight a).bijective

theorem cancels {m : ℕ} (a : Fin (m+1)) (f : Fin m → Fin m) (der : ∀ i, back a f i ≠ i) :
    step (back a f)=lift a f := by
  have act : positions (back a f) = List.finRange (m+1) := by
    apply List.filter_eq_self.mpr
    intro i _; simpa using der i
  have each (u : Fin (m+1)) : step (back a f) (u+a)=back a f u := by
    let i : Fin (List.finRange (m+1)).length := ⟨u.val,by simpa using u.isLt⟩
    have d := read_in_list (back a f) _ act (0 : Fin (m+1)) a (by simp [List.finRange_succ])
      (back_zero a f) i
    simpa [i,List.get_finRange, Fin.add_def] using d
  funext z
  have t := each (z-a)
  simpa [back] using t

theorem first_back {m k : ℕ} (a : Fin (m+1)) {f : Fin m → Fin m} (h : First f k)
    (der : ∀ i, back a f i ≠ i) : First (back a f) (k+1) := by
  have hc := cancels a f der
  have hl := first_lift a h
  refine ⟨?_,?_⟩
  · change (step^[k+1]) (back a f)=id
    rw [Function.iterate_succ_apply,hc]; exact hl.1
  · intro j hj
    cases j with
    | zero => exact False.elim (der 0 (congrFun hj 0))
    | succ j =>
      have d : (step^[j]) (lift a f)=id := by
        simpa only [Function.iterate_succ_apply,hc] using (show (step^[j+1]) (back a f)=id from hj)
      exact Nat.succ_le_succ (hl.2 d)

end OptimistBack
namespace OptimistWitness
private def Tracked (m i v : ℤ) := ∃ u a b t : ℤ, 10 ≤ u ∧ 0 ≤ t ∧ 0 ≤ a ∧ a < u ∧ 0 ≤ b ∧ b < u ∧
  m=u+4*t ∧ i=I u a t ∧ v=V u b t ∧ ((u=10 ∧ Seed a b) ∨ (14 ≤ u ∧ Born u a b))

theorem tracked_bounds {m i v : ℤ} (h : Tracked m i v) : 0 ≤ i ∧ i < m ∧ 0 ≤ v ∧ v < m := by
  obtain ⟨u,a,b,t,hu,ht,ha0,ha,hb0,hb,rfl,rfl,rfl,_⟩ := h
  simp only [I,V]
  split_ifs <;> omega

theorem tracked_safe {m i v : ℤ} (h : Tracked m i v) : Safe m i v := by
  obtain ⟨u,a,b,t,hu,ht,ha0,ha,hb0,hb,rfl,rfl,rfl,h | h⟩ := h
  · obtain ⟨rfl,hs⟩ := h; exact seed_safe _ _ _ ht hs
  · exact born_safe _ _ _ _ h.1 ht h.2

theorem track_succ {m i v : ℤ} (h : Tracked m i v) : Tracked (m+4) (i4 m i) (v4 m v) := by
  obtain ⟨u,a,b,t,hu,ht,ha0,ha,hb0,hb,rfl,rfl,rfl,how⟩ := h
  have eq := iterate_block u a b t hu ht ⟨ha0,ha⟩ ⟨hb0,hb⟩
  exact ⟨u,a,b,t+1,hu,by omega,ha0,ha,hb0,hb,by ring,eq.1,eq.2,how⟩

theorem track_seed {i v : ℤ} (hs : Seed i v) (hi : 0 ≤ i ∧ i < 10) (hv : 0 ≤ v ∧ v < 10) :
    Tracked 10 i v :=
  ⟨10,i,v,0,by decide,by decide,hi.1,hi.2,hv.1,hv.2,by decide,by simp [I],by simp [V],Or.inl ⟨rfl,hs⟩⟩

theorem track_born {u i v : ℤ} (hu : 14 ≤ u) (h : Born u i v) : Tracked u i v := by
  have bounds : 0 ≤ i ∧ i < u ∧ 0 ≤ v ∧ v < u := by unfold Born at h; omega
  exact ⟨u,i,v,0,by omega,by omega,bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2,by ring,
    by simp [I],by simp [V],Or.inr ⟨hu,h⟩⟩

private def P1 (m i v : ℤ) := (i=0 ∧ v=2) ∨ ∃ x y, Tracked m x y ∧ i=i1 m x ∧ v=v1 y
private def P2 (m i v : ℤ) := (i=0 ∧ v=m-1) ∨ (i=3 ∧ v=2) ∨ ∃ x y, Tracked m x y ∧ i=i2 x ∧ v=v2 m y
private def P3 (m i v : ℤ) := (i=0 ∧ v=m+1) ∨ (i=2 ∧ v=m-1) ∨ (i=5 ∧ v=2) ∨
    ∃ x y, Tracked m x y ∧ i=i3 m x ∧ v=v3 m y
private def Carries (m a : ℤ) (P Q : ℤ → ℤ → Prop) :=
  Q 0 a ∧ ∀ i v, P i v → Q (position m a i) (letter a v)
private def Der (P : ℤ → ℤ → Prop) := ∀ i v, P i v → i ≠ v

theorem phase_der (m : ℤ) (hm : 10 ≤ m) :
    Der (Tracked m) ∧ Der (P1 m) ∧ Der (P2 m) ∧ Der (P3 m) := by
  refine ⟨fun _ _ h => (tracked_safe h).1,?_,?_,?_⟩
  · rintro _ _ (⟨rfl,rfl⟩ | ⟨x,y,h,rfl,rfl⟩)
    · decide
    · exact (tracked_safe h).2.1
  · rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨x,y,h,rfl,rfl⟩)
    · omega
    · decide
    · exact (tracked_safe h).2.2.1
  · rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨x,y,h,rfl,rfl⟩)
    · omega
    · omega
    · decide
    · exact (tracked_safe h).2.2.2

theorem phases (m : ℤ) (hm : 10 ≤ m) :
    Carries m 2 (Tracked m) (P1 m) ∧ Carries (m+1) (m-1) (P1 m) (P2 m) ∧
    Carries (m+2) (m+1) (P2 m) (P3 m) ∧ Carries (m+3) 3 (P3 m) (Tracked (m+4)) := by
  have bc {x y : ℤ} (h : Tracked m x y) :=
    block_coordinates m x y hm ⟨(tracked_bounds h).1,(tracked_bounds h).2.1⟩ (tracked_bounds h).2.2
  refine ⟨⟨Or.inl ⟨rfl,rfl⟩,?_⟩,⟨Or.inl ⟨rfl,rfl⟩,?_⟩,⟨Or.inl ⟨rfl,rfl⟩,?_⟩,⟨?_,?_⟩⟩
  · intro x y h
    exact Or.inr ⟨x,y,h,(bc h).1,(bc h).2.1⟩
  · rintro _ _ (⟨rfl,rfl⟩ | ⟨x,y,h,rfl,rfl⟩)
    · exact Or.inr (Or.inl (by simp (disch := omega) [position,letter] <;> omega))
    · exact Or.inr (Or.inr ⟨x,y,h,(bc h).2.2.1,(bc h).2.2.2.1⟩)
  · rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨x,y,h,rfl,rfl⟩)
    · exact Or.inr (Or.inl (by simp (disch := omega) [position,letter] <;> omega))
    · exact Or.inr (Or.inr (Or.inl (by simp (disch := omega) [position,letter] <;> omega)))
    · exact Or.inr (Or.inr (Or.inr ⟨x,y,h,(bc h).2.2.2.2.1,(bc h).2.2.2.2.2.1⟩))
  · exact track_born (by omega) (Or.inl ⟨rfl,rfl⟩)
  · rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨x,y,h,rfl,rfl⟩)
    · apply track_born (by omega)
      exact Or.inr (Or.inr (Or.inl (by simp (disch := omega) [position,letter] <;> omega)))
    · apply track_born (by omega)
      exact Or.inr (Or.inr (Or.inr (by simp (disch := omega) [position,letter] <;> omega)))
    · apply track_born (by omega)
      exact Or.inr (Or.inl (by simp (disch := omega) [position,letter] <;> omega))
    · rw [(bc h).2.2.2.2.2.2.1,(bc h).2.2.2.2.2.2.2]
      exact track_succ h

end OptimistWitness
namespace OptimistExtremal
open OptimistWitness OptimistEndpoint OptimistBack OptimistLift OMA.S_oeis_a345453

theorem old_value {m : ℕ} (a : Fin (m+1)) (j : Fin m) :
    ((a.succAbove j).val : ℤ)=letter a.val j.val := by
  by_cases e : j.castSucc < a
  · rw [Fin.succAbove_of_castSucc_lt a j e]; change j.val < a.val at e
    simp [letter,e]
  · rw [Fin.succAbove_of_le_castSucc a j (le_of_not_gt e)]; change ¬ j.val < a.val at e
    simp [letter,e]

theorem old_index {m : ℕ} (a : Fin (m+1)) (j : Fin m) :
    (((a.succAbove j)-a).val : ℤ)=position m a.val j.val := by
  by_cases e : j.castSucc < a
  · rw [Fin.succAbove_of_castSucc_lt a j e, Fin.val_sub]
    change j.val < a.val at e
    have hh : m+1-a.val+j.val < m+1 := by omega
    change (((m+1-a.val+j.val)%(m+1) : ℕ) : ℤ)=_
    rw [Nat.mod_eq_of_lt hh]
    simp (disch := omega) [position]
    omega
  · rw [Fin.succAbove_of_le_castSucc a j (le_of_not_gt e)]
    change ¬ j.val < a.val at e
    have hk : a ≤ j.succ := by change a.val ≤ j.val+1; omega
    rw [Fin.sub_val_of_le hk]
    simp (disch := omega) [position]
    omega

private def Run (n k : ℕ) (P : ℤ → ℤ → Prop) := ∃ f : Fin n → Fin n, Function.Bijective f ∧
  First f k ∧ ∀ j, P j.val (f j).val

theorem extend_run {n k : ℕ} {a : ℤ} {P Q : ℤ → ℤ → Prop}
    (h : Run n k P) (ha : 0 ≤ a ∧ a ≤ n) (c : Carries n a P Q) (no : Der Q) :
    Run (n+1) (k+1) Q := by
  obtain ⟨f,b,hf,hP⟩ := h
  let A : Fin (n+1) := ⟨a.toNat,by omega⟩
  have haA : (A.val : ℤ)=a := by change (a.toNat : ℤ)=a; omega
  have allQ (z : Fin (n+1)) : Q ((z-A).val : ℤ) ((lift A f z).val : ℤ) := by
    refine Fin.succAboveCases A ?_ (fun u => ?_) z
    · simpa [haA] using c.1
    · rw [lift_old,old_index,old_value,haA]
      exact c.2 _ _ (hP u)
  have covers (i : Fin (n+1)) : Q (i.val : ℤ) ((back A f i).val : ℤ) := by
    simpa only [add_sub_cancel_right,back] using allQ (i+A)
  have der (i : Fin (n+1)) : back A f i ≠ i := fun e => no _ _ (covers i) (by rw [e])
  exact ⟨back A f,back_bij A b,first_back A hf der,covers⟩

theorem four {n k : ℕ} (hn : 10 ≤ n) (h : Run n k (Tracked n)) :
    Run (n+1) (k+1) (P1 n) ∧ Run (n+2) (k+2) (P2 n) ∧
    Run (n+3) (k+3) (P3 n) ∧ Run (n+4) (k+4) (Tracked (n+4)) := by
  have hI : (10:ℤ) ≤ n := by exact_mod_cast hn
  have c := phases n hI
  have d := phase_der n hI
  have r1 := extend_run h (a:=2) (by omega) c.1 d.2.1
  have r2 := extend_run r1 (a:=(n:ℤ)-1) (by omega) (by exact_mod_cast c.2.1) d.2.2.1
  have r3 := extend_run r2 (a:=(n:ℤ)+1) (by omega) (by exact_mod_cast c.2.2.1) d.2.2.2
  have r4 := extend_run r3 (a:=3) (by omega) (by exact_mod_cast c.2.2.2) (phase_der ((n:ℤ)+4) (by omega)).1
  exact ⟨r1,r2,r3,r4⟩

private def ten : Fin 10 → Fin 10 := ![5,7,4,2,0,9,3,6,1,8]
theorem seed_run : Run 10 8 (Tracked 10) := by
  refine ⟨ten,?_,?_,?_⟩
  · apply (show Function.Injective ten → Function.Bijective ten from fun h => ⟨h,Finite.injective_iff_surjective.mp h⟩)
    decide
  · constructor
    · decide
    · intro j hj; by_contra he
      have hj' : j < 8 := by omega
      interval_cases j <;> contradiction
  · intro j; apply track_seed
    · fin_cases j <;> unfold Seed <;> decide
    · omega
    · omega

end OptimistExtremal
namespace OptimistSharp
open OptimistWitness OptimistExtremal OptimistEndpoint OptimistBack OptimistLift OMA.S_oeis_a345453

private def Realized (n k : ℕ) := ∃ f : Fin n → Fin n, Function.Bijective f ∧ First f k

theorem of_run {n k : ℕ} {P : ℤ → ℤ → Prop} (h : Run n k P) : Realized n k := by
  obtain ⟨f,b,h,_⟩ := h; exact ⟨f,b,h⟩

theorem block_runs (t : ℕ) : Run (10+4*t) (8+4*t) (Tracked (10+4*(t:ℤ))) := by
  induction t with
  | zero => simpa using seed_run
  | succ t ih =>
    have e : Run (10+4*t) (8+4*t) (Tracked ((10+4*t : ℕ) : ℤ)) := by exact_mod_cast ih
    have d := (four (by omega) e).2.2.2
    simpa [Nat.mul_succ,Int.mul_add,add_assoc] using d

theorem large (n : ℕ) (hn : 10 ≤ n) : Realized n (n-2) := by
  let t := (n-10)/4
  have a : Run (10+4*t) (8+4*t) (Tracked ((10+4*t : ℕ) : ℤ)) := by exact_mod_cast block_runs t
  have b := four (by omega) a
  have cases4 : n=10+4*t ∨ n=(10+4*t)+1 ∨ n=(10+4*t)+2 ∨ n=(10+4*t)+3 := by dsimp [t]; omega
  rcases cases4 with h | h | h | h
  · convert of_run a using 1 <;> omega
  · convert of_run b.1 using 1 <;> omega
  · convert of_run b.2.1 using 1 <;> omega
  · convert of_run b.2.2.1 using 1 <;> omega

theorem finite_witness {n k : ℕ} (f : Fin n → Fin n) (inj : Function.Injective f)
    (endAt : (step^[k]) f=id) (prior : ∀ j : Fin k, (step^[j.val]) f ≠ id) :
    Realized n k := by
  refine ⟨f,⟨inj,Finite.injective_iff_surjective.mp inj⟩,endAt,?_⟩
  intro j hj
  by_contra he
  exact prior ⟨j,by omega⟩ hj

theorem realized_max (n : ℕ) (hn : 2 ≤ n) : Realized n (n-2) := by
  by_cases h : 10 ≤ n
  · exact large n h
  have lt : n ≤ 9 := by omega
  interval_cases n
  · exact finite_witness ![0,1] (by decide) (by decide) (by decide)
  · exact finite_witness ![1,2,0] (by decide) (by decide) (by decide)
  · exact finite_witness ![1,0,3,2] (by decide) (by decide) (by decide)
  · exact finite_witness ![2,4,3,1,0] (by decide) (by decide) (by decide)
  · exact finite_witness ![1,5,4,2,0,3] (by decide) (by decide) (by decide)
  · exact finite_witness ![3,2,0,4,1,6,5] (by decide) (by decide) (by decide)
  · exact finite_witness ![3,5,1,7,6,4,2,0] (by decide) (by decide) (by decide)
  · exact finite_witness ![8,3,5,1,7,6,4,2,0] (by decide) (by decide) (by decide)

theorem count_pos {n k : ℕ} : 0 < count n k ↔ Realized n k := by
  classical
  unfold count
  rw [Finset.card_pos]
  constructor
  · rintro ⟨p,hp⟩; exact ⟨p,p.bijective,(Finset.mem_filter.mp hp).2⟩
  · rintro ⟨f,b,h⟩
    exact ⟨Equiv.ofBijective f b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

theorem add_fixed {n k : ℕ} (h : Realized n k) : Realized (n+1) k := by
  obtain ⟨f,b,t⟩ := h
  let a : Fin (n+1) := 0
  have sur : Function.Surjective (lift a f) := by
    intro z; refine Fin.succAboveCases a ⟨a,lift_self a f⟩ (fun u => ?_) z
    obtain ⟨v,hv⟩ := b.2 u; exact ⟨a.succAbove v,by simp [hv]⟩
  exact ⟨lift a f,⟨Finite.injective_iff_surjective.mpr sur,sur⟩,first_lift a t⟩

/-- The nonzero part of every row n≥3 is exactly the interval [0,n−2]. -/
theorem row_support (n k : ℕ) (hn : 3 ≤ n) : 0 < count n k ↔ k+2 ≤ n := by
  constructor
  · intro h
    by_contra contra
    have zero := vanishing (n:=n) (k:=k) (by omega) (by omega)
    omega
  · intro h
    apply count_pos.mpr
    clear hn
    induction n, h using Nat.le_induction with
    | base => simpa using realized_max (k+2) (by omega)
    | succ m hm ih => exact add_fixed ih

end OptimistSharp
namespace OptimistTail
open OptimistWitness OptimistExtremal OptimistSharp OptimistEndpoint OptimistBack OptimistLift OMA.S_oeis_a345453
private abbrev Level (n k : ℕ) := {p : Equiv.Perm (Fin n) // First (p : Fin n → Fin n) k}
private theorem level_card (n k : ℕ) : Fintype.card (Level n k) = count n k := by
  classical
  unfold Level count
  rw [Fintype.card_subtype]

private noncomputable def forward {k : ℕ} (p : Level (k+3) (k+1)) : Level (k+3) k :=
  let sur := step_surjective p.val.surjective
  ⟨Equiv.ofBijective (step (p.val : Fin (k+3) → Fin (k+3))) ⟨Finite.injective_iff_surjective.mpr sur,sur⟩,
    next_first p.property⟩

theorem front_injective (k : ℕ) (hk : 2 ≤ k) : Function.Injective (@forward k) := by
  intro p q eq
  have he : step (p.val : Fin (k+3) → Fin (k+3)) = step (q.val : Fin (k+3) → Fin (k+3)) :=
    congrArg (fun (v : Level (k+3) k) => (v.val : Fin (k+3) → Fin (k+3))) eq
  apply Subtype.ext
  exact Equiv.Perm.ext (congrFun (extreme_injection p.val.bijective q.val.bijective p.property q.property hk he))

theorem front_moves_zero (k : ℕ) (hk : 2 ≤ k) (p : Level (k+3) (k+1)) : (forward p).val 0 ≠ 0 := by
  intro hz
  have head : (positions (p.val : Fin (k+3) → Fin (k+3))).head? = some 0 := by
    rw [full_positions _ p.val.bijective p.property hk]
    simp [List.finRange_succ]
  have np := new_pivot_fixed p.val.injective _ head
  have eq := unique_end_fixed _ (forward p).val.bijective (forward p).property hk hz np.2
  exact (mem_positions.mp (List.mem_of_mem_head? head)) eq.symm

private noncomputable def fixed {k : ℕ} (p : Level (k+2) k) : Level (k+3) k := by
  let a : Fin (k+3) := 0
  have sur : Function.Surjective (lift a p.val) := by
    intro z; refine Fin.succAboveCases a ⟨a,lift_self a p.val⟩ (fun u => ?_) z
    obtain ⟨v,hv⟩ := p.val.surjective u; exact ⟨a.succAbove v,by simp [hv]⟩
  exact ⟨Equiv.ofBijective (lift a p.val) ⟨Finite.injective_iff_surjective.mpr sur,sur⟩,first_lift a p.property⟩

theorem fixed_zero {k : ℕ} (p : Level (k+2) k) : (fixed p).val 0 = 0 := by
  change lift (0 : Fin ((k+2)+1)) p.val 0 = 0
  exact lift_self _ _

theorem fixed_injective (k : ℕ) : Function.Injective (@fixed k) := by
  intro p q eq
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro u
  let a : Fin (k+3) := 0
  apply (Fin.strictMono_succAbove a).injective
  have he := congrArg (fun (v : Level (k+3) k) => v.val (a.succAbove u)) eq
  change lift a p.val (a.succAbove u)=lift a q.val (a.succAbove u) at he
  simpa only [lift_old] using he

theorem gap (k : ℕ) (hk : 2 ≤ k) : count (k+3) (k+1) + count (k+2) k ≤ count (k+3) k := by
  classical
  let F : Level (k+3) (k+1) ⊕ Level (k+2) k → Level (k+3) k := Sum.elim forward fixed
  have disjoint (p : Level (k+3) (k+1)) (q : Level (k+2) k) (he : forward p = fixed q) : False :=
    front_moves_zero k hk p ((congrArg (fun (w : Level (k+3) k) => w.val 0) he).trans (fixed_zero q))
  have inj : Function.Injective F := by
    rintro (p | p) (q | q) he
    · exact congrArg Sum.inl (front_injective k hk he)
    · exact (disjoint p q he).elim
    · exact (disjoint q p he.symm).elim
    · exact congrArg Sum.inr (fixed_injective k he)
  simpa only [Fintype.card_sum,level_card] using Fintype.card_le_of_injective F inj

theorem strict_tail (n : ℕ) (hn : 5 ≤ n) :
    count n (n-1)=0 ∧ 0 < count n (n-2) ∧ count n (n-2) < count n (n-3) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  have hk : 2 ≤ k := by omega
  have g := gap k hk
  have h := (row_support (k+2) k (by omega)).2 (by omega)
  have hpos := (row_support (k+3) (k+1) (by omega)).2 (by omega)
  refine ⟨vanishing (by omega) (by omega),?_,?_⟩
  · rwa [show k+3-2=k+1 by omega]
  · have eq1 : k+3-2=k+1 := by omega
    have eq0 : k+3-3=k := by omega
    rw [eq1,eq0]
    omega

end OptimistTail
namespace OMA.R_oeis_a345453_R2
open OMA.S_oeis_a345453 OptimistEndpoint OptimistSharp OptimistTail
open Finset

/-- The sublevel part of a row rises until it reaches the height of its last nonzero column. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ i j : ℕ, 1 ≤ i → i ≤ j → j+3 < n →
  min (count n (n-2)) (count n i) ≤ count n j

/-- Above the terminal height every superlevel set of the interior columns is an interval. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ i j t : ℕ, 1 ≤ i → i < j → j < t → t+3 ≤ n →
  count n (n-2) < min (count n i) (count n t) → min (count n i) (count n t) ≤ count n j

theorem initial_one (n : ℕ) : count n 0=1 := by
  classical
  have he (p : Equiv.Perm (Fin n)) : First (p : Fin n → Fin n) 0 ↔ p=Equiv.refl _ := by
    constructor
    · intro h; exact Equiv.Perm.ext (congrFun h.1)
    · rintro rfl; exact ⟨rfl,fun _ _ => Nat.zero_le _⟩
  unfold count
  have same : (univ.filter fun p : Equiv.Perm (Fin n) => First (p : Fin n → Fin n) 0)={Equiv.refl _} := by
    ext p; simp [he]
  change (univ.filter fun p : Equiv.Perm (Fin n) => First (p : Fin n → Fin n) 0).card=1
  simp [same]

private theorem valleys (lo : H1) (hi : H2) {n i j t : ℕ}
    (hij : i ≤ j) (hjt : j ≤ t) (ht : t < n) :
    min (count n i) (count n t) ≤ count n j := by
  by_cases ij : i=j
  · subst j; exact min_le_left _ _
  by_cases jt : j=t
  · subst t; exact min_le_right _ _
  have hn : 3 ≤ n := by omega
  by_cases zero : i=0
  · subst i
    have pos := (row_support n j hn).2 (by omega)
    rw [initial_one]
    exact (min_le_left _ _).trans (by omega)
  by_cases terminal : t+1=n
  · have van : count n t=0 := vanishing (by omega) (by omega)
    simp [van]
  have n5 : 5 ≤ n := by omega
  have tail := (strict_tail n n5).2.2
  have cap (u : ℕ) (hu : i ≤ u) (hu' : u+3 ≤ n) : min (count n (n-2)) (count n i) ≤ count n u := by
    by_cases edge : u+3=n
    · have h : u=n-3 := by omega
      exact (min_le_left _ _).trans (h ▸ tail.le)
    · exact lo n n5 i u (by omega) hu (by omega)
  have lower := cap j hij (by omega)
  by_cases cheap : min (count n i) (count n t) ≤ count n (n-2)
  · exact (le_min cheap (min_le_left _ _)).trans lower
  have tall : count n (n-2) < min (count n i) (count n t) := by omega
  have earlier : t+3 ≤ n := by
    by_contra hn'
    have h : t=n-2 := by omega
    rw [h] at tall
    exact (not_lt_of_ge (min_le_right _ _)) tall
  exact hi n n5 i j t (by omega) (by omega) (by omega) earlier tall

private theorem between {n i j t : ℕ} (u : type_of% @OMA.S_oeis_a345453.main)
    (hn : 0 < n) (ij : i ≤ j) (jt : j ≤ t) (tn : t < n) :
    min (count n i) (count n t) ≤ count n j := by
  obtain ⟨p,hp,left,right⟩ := u n hn
  by_cases side : j ≤ p
  · have rise {a b : ℕ} (ab : a ≤ b) (bp : b ≤ p) : count n a ≤ count n b := by
      induction b, ab using Nat.le_induction with
      | base => exact le_rfl
      | succ k h ih => exact (ih (by omega)).trans (left k (by omega))
    exact (min_le_left _ _).trans (rise ij side)
  · have fall {a b : ℕ} (pa : p ≤ a) (ab : a ≤ b) (bn : b < n) : count n b ≤ count n a := by
      induction b, ab using Nat.le_induction with
      | base => exact le_rfl
      | succ k h ih => exact (right k (by omega) bn).trans (ih (by omega))
    exact (min_le_right _ _).trans (fall (by omega) jt tn)

theorem necessary (u : type_of% @OMA.S_oeis_a345453.main) : H1 ∧ H2 := by
  constructor
  · intro n hn i j hi ij jn
    simpa [min_comm] using between (n:=n) (i:=i) (j:=j) (t:=n-2) u (by omega) ij (by omega) (by omega)
  · intro n hn i j t hi ij jt tn ht
    exact between u (by omega) ij.le jt.le (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a345453.main := by
  intro lo hi n hn
  obtain ⟨p,hp,hmax⟩ := (Finset.range n).exists_max_image (count n) (Finset.nonempty_range_iff.mpr (by omega))
  have p_lt := Finset.mem_range.mp hp
  have mx (v : ℕ) (hv : v<n) := hmax v (Finset.mem_range.mpr hv)
  refine ⟨p,p_lt,?_,?_⟩
  · intro j hj
    have v := valleys lo hi (n:=n) (i:=j) (j:=j+1) (t:=p) (by omega) (by omega) p_lt
    rwa [min_eq_left (mx _ (by omega))] at v
  · intro j hpj hj
    have v := valleys lo hi (n:=n) (i:=p) (j:=j) (t:=j+1) hpj (by omega) hj
    rwa [min_eq_right (mx _ hj)] at v

end OMA.R_oeis_a345453_R2


