import OMAStatements.S_arxiv_2205_12017

/-!
# Strong sequenceability from connected exceptional sets and a finite gap

Credit: @vick33, OpenAI Codex with GPT-6.2 Astra; original statement @jarrettbranch.
A constructive adjacent swap glues orderings when minimal zero-sum subsets respect a partition.
Cutting a zero-sum cycle handles sets whose negative total is absent. A finite quotient of the
finitely generated subgroup preserves the labels, and its ordering lifts to the original group.
H1 is Costa, Della Fiore, Fontana and Vena, Theorems 1.4 and 1.5, arXiv:2603.20961.
H2 is Nguyen, Tran and Vu, Theorem 1.5, arXiv:2610.40712. Its ordering concerns nonempty
partial sums only. H3 and H4 are the remaining open problems.
-/
namespace OMA.R_arxiv_2205_12017_R2
open scoped BigOperators
variable {G : Type} [AddCommGroup G] [DecidableEq G]

private abbrev Valid (l : List G) : Prop := ∀ i j : ℕ, i < j → j ≤ l.length →
  (l.take i).sum = (l.take j).sum → i=0 ∧ j=l.length

private abbrev Separated (A B : Finset G) : Prop :=
  ∀ C ⊆ A, ∀ D ⊆ B, (∑ x ∈ C,x)+(∑ x ∈ D,x)=0 →
    (∑ x ∈ C,x)=0 ∧ (∑ x ∈ D,x)=0

private abbrev pref (l : List G) (i : ℕ) := (l.take i).sum

private theorem component_progress {l : List G} (hv : Valid l) (hz : 0 ∉ l)
    {i j : ℕ} (hij : i ≤ j) (hle : j ≤ l.length) (h : pref l i = pref l j) :
    i=j ∨ (i=0 ∧ j=l.length ∧ 2≤l.length) := by
  rcases Nat.eq_or_lt_of_le hij with e | e
  · exact Or.inl e
  obtain ⟨rfl,rfl⟩ := hv _ _ e hle h
  refine Or.inr ⟨rfl,rfl,?_⟩
  cases l with
  | nil => simp at e
  | cons a t =>
    cases t with
    | nil => simpa [pref] using (show False from hz (by simpa [pref] using h))
    | cons b t => simp

private theorem delta_eq {l : List G} {i j : ℕ} (h : i≤j) :
    pref l j = pref l i + ((l.drop i).take (j-i)).sum := by
  conv_lhs => rw [show j=i+(j-i) by omega]
  simp [pref,List.take_add]

private theorem separated_prefix {A B : Finset G} (hs : Separated A B)
    {u v : List G} (hu : u.Nodup) (hv : v.Nodup) (hA : u.toFinset = A) (hB : v.toFinset = B)
    {i j a b : ℕ} (hij : i≤j) (hab : a≤b)
    (he : pref u i+pref v a=pref u j+pref v b) :
    pref u i=pref u j ∧ pref v a=pref v b := by
  let c := (u.drop i).take (j-i)
  let d := (v.drop a).take (b-a)
  have hc : c.Nodup := (List.take_sublist ..).nodup ((List.drop_sublist ..).nodup hu)
  have hd : d.Nodup := (List.take_sublist ..).nodup ((List.drop_sublist ..).nodup hv)
  have hca : c.toFinset ⊆ A := by
    intro x h
    rw [← hA,List.mem_toFinset]
    exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp h))
  have hdb : d.toFinset ⊆ B := by
    intro x h
    rw [← hB,List.mem_toFinset]
    exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp h))
  have h1 : pref u j = pref u i+c.sum := delta_eq hij
  have h2 : pref v b = pref v a+d.sum := delta_eq hab
  have h3 : c.sum+d.sum=0 := by
    apply add_left_cancel (a := pref u i + pref v a)
    calc
      (pref u i+pref v a)+(c.sum+d.sum) = (pref u i+c.sum)+(pref v a+d.sum) := by abel
      _ = (pref u i+pref v a)+0 := by rw [← h1,← h2,← he,add_zero]
  have hsc : (∑ x ∈ c.toFinset,x)=c.sum := by simpa using List.sum_toFinset id hc
  have hsd : (∑ x ∈ d.toFinset,x)=d.sum := by simpa using List.sum_toFinset id hd
  obtain ⟨h0,h4⟩ := hs _ hca _ hdb (by rwa [hsc,hsd])
  rw [hsc] at h0; rw [hsd] at h4
  simp_all

private def leftIndex (m i : ℕ) := if i ≤ m then i else if i = m + 1 then m else m+1
private def rightIndex (m i : ℕ) := if i ≤ m then 0 else if i = m + 1 then 1 else i-m-1

private theorem woven_prefix (u v : List G) (a b : G) (i : ℕ) :
    pref (u++b::a::v) i =
      pref (u++[a]) (leftIndex u.length i) + pref (b::v) (rightIndex u.length i) := by
  by_cases h : i≤u.length
  · simp [pref,leftIndex,rightIndex,h,List.take_append_of_le_length h]
  by_cases h1 : i=u.length+1
  · subst i; simp [pref,leftIndex,rightIndex,List.take_append,List.take_of_length_le (show u.length ≤ u.length+1 by omega)]
  obtain ⟨r,hr⟩ : ∃ r, i=u.length+2+r := ⟨i-u.length-2,by omega⟩
  subst i
  have ht : u.length ≤ u.length+2+r := by omega
  have hU : u.length ≤ u.length+1 := by omega
  have hR : u.length+2+r-u.length = r+2 := by omega
  simp [pref,leftIndex,rightIndex,h,h1,List.take_append,List.take_of_length_le ht,List.take_of_length_le hU,hR]
  abel

theorem woven_valid {u v : List G} {a b : G}
    (hu : (u++[a]).Nodup) (hv : (b::v).Nodup)
    (huz : 0 ∉ u++[a]) (hvz : 0 ∉ b::v)
    (hU : Valid (u++[a])) (hV : Valid (b::v))
    (hs : Separated (u++[a]).toFinset (b::v).toFinset) :
    Valid (u++b::a::v) := by
  intro i j hij hj he
  change pref _ i = pref _ j at he
  rw [woven_prefix,woven_prefix] at he
  simp only [List.length_append,List.length_cons] at hj ⊢
  let m:=u.length
  have hl : leftIndex m i≤leftIndex m j := by unfold leftIndex;split_ifs <;> omega
  have hr : rightIndex m i≤rightIndex m j := by unfold rightIndex;split_ifs <;> omega
  obtain ⟨h1,h2⟩ := separated_prefix hs hu hv rfl rfl hl hr he
  have h3 := component_progress hU huz hl (by simp [leftIndex,m]; split_ifs <;> omega) h1
  have h4 := component_progress hV hvz hr (by simp [rightIndex,m];split_ifs <;> omega) h2
  simp only [List.length_append,List.length_cons] at h3 h4
  change leftIndex m i=leftIndex m j ∨ leftIndex m i=0 ∧ leftIndex m j=m+1 ∧ 2 ≤ m+1 at h3
  change rightIndex m i=rightIndex m j ∨ rightIndex m i=0 ∧ rightIndex m j=v.length+1 ∧ 2≤v.length+1 at h4
  change j ≤ m+(v.length+1+1) at hj
  change i=0 ∧ j=m+(v.length+1+1)
  simp only [leftIndex,rightIndex] at h3 h4
  by_cases e1 : i ≤ m <;> by_cases e2 : i=m+1 <;> by_cases e3 : j ≤ m <;> by_cases e4 : j=m+1 <;>
    simp [e1,e2,e3,e4] at h3 h4 <;> first | omega | obtain ⟨rfl,hbad⟩ := h4; simp at hbad


/-- The registered strong partial-sums condition. -/
private abbrev Sequenceable (S : Finset G) : Prop := OMA.S_arxiv_2205_12017.Sequenceable S

theorem union_sequenceable {A B : Finset G} (hAB : Disjoint A B)
    (hz : 0 ∉ A∪B) (hs : Separated A B) (hA : Sequenceable A) (hB : Sequenceable B) :
    Sequenceable (A∪B) := by
  obtain ⟨U,hU,rfl,hu⟩ := hA
  obtain ⟨V,hV,rfl,hv⟩ := hB
  rcases List.eq_nil_or_concat U with rfl | ⟨u,a,rfl⟩
  · simpa using (show Sequenceable V.toFinset from ⟨V,hV,rfl,hv⟩)
  cases V with
  | nil => simpa using (show Sequenceable (u.concat a).toFinset from ⟨_,hU,rfl,hu⟩)
  | cons b v =>
    simp only [List.concat_eq_append] at *
    have hcat : ((u++[a])++b::v).Nodup := by
      apply hU.append hV
      intro x hx hy
      exact Finset.disjoint_left.mp hAB (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
    have hperm := (List.Perm.swap a b v).append_left u
    have hu0 : 0 ∉ u++[a] := fun h => hz (Finset.mem_union_left _ (List.mem_toFinset.mpr h))
    have hv0 : 0 ∉ b::v := fun h => hz (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
    refine ⟨u++b::a::v,hperm.nodup_iff.mpr (by simpa using hcat),?_,woven_valid hU hV hu0 hv0 hu hv hs⟩
    ext x; simp [or_left_comm]

/-- Every proper zero sum is reducible until a minimal nonempty zero-sum subset is reached. -/
private abbrev Atom (T : Finset G) : Prop := T.Nonempty ∧ (∑ x ∈ T,x)=0 ∧
  ∀ W ⊂ T, W.Nonempty → (∑ x ∈ W,x)≠0

private theorem by_atoms {S : Finset G} {P : Finset G → Prop} (h0 : P ∅)
    (hat : ∀ T ⊆ S, Atom T → P T)
    (hu : ∀ C D, Disjoint C D → P C → P D → P (C∪D)) :
    ∀ T ⊆ S, (∑ x ∈ T,x)=0 → P T := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hTS hT
    rcases T.eq_empty_or_nonempty with rfl|hne
    · exact h0
    by_cases h : ∀ W ⊂ T, W.Nonempty → (∑ x ∈ W,x)≠0
    · exact hat T hTS ⟨hne,hT,h⟩
    push Not at h
    obtain ⟨W,hWT,hW,hz⟩ := h
    have hsmall : T\W ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
      intro he
      obtain ⟨x,hx⟩ := hW
      have hh : x∈T\W := by rw [he];exact hWT.subset hx
      exact (Finset.mem_sdiff.mp hh).2 hx
    have hz' : (∑ x ∈ T\W,x)=0 := by
      have hh := Finset.sum_sdiff hWT.subset (f:=id)
      simpa [hz,hT] using hh
    have hUnion : (T\W)∪W=T := by ext x;by_cases hx : x∈W <;> simp [hx] <;> exact hWT.subset hx
    rw [← hUnion]
    exact hu _ _ Finset.sdiff_disjoint (ih _ hsmall (Finset.sdiff_subset.trans hTS) hz')
      (ih _ hWT (hWT.subset.trans hTS) hz)

private theorem side_zero {A B S : Finset G} (hAB : Disjoint A B)
    (hat : ∀ T ⊆ S, Atom T → T⊆A ∨ T⊆B) :
    ∀ T ⊆ S, (∑ x ∈ T,x)=0 → (∑ x ∈ T∩A,x)=0 := by
  apply by_atoms (P:=fun T => (∑ x ∈ T∩A,x)=0)
  · simp
  · intro T hT ha
    rcases hat T hT ha with h|h
    · simpa [Finset.inter_eq_left.mpr h] using ha.2.1
    · have he : T∩A=∅ := Finset.disjoint_iff_inter_eq_empty.mp (hAB.symm.mono_left h)
      simp [he]
  · intro C D hd hc he
    rw [Finset.union_inter_distrib_right,Finset.sum_union (hd.mono (Finset.inter_subset_left) (Finset.inter_subset_left)),hc,he,add_zero]

theorem separated_of_monochromatic_atoms {A B : Finset G} (hAB : Disjoint A B)
    (hat : ∀ T ⊆ A∪B, Atom T → T⊆A ∨ T⊆B) : Separated A B := by
  intro C hC D hD he
  have hd : Disjoint C D := hAB.mono hC hD
  have hs : C∪D⊆A∪B := Finset.union_subset_union hC hD
  have ht : (∑ x ∈ C∪D,x)=0 := by rwa [Finset.sum_union hd]
  have h1 := side_zero hAB hat _ hs ht
  have hi : (C∪D)∩A=C := by
    ext x
    have hx : x∈D → x∉A := fun h => Finset.disjoint_right.mp hAB (hD h)
    aesop
  rw [hi] at h1
  exact ⟨h1,by simpa [h1] using he⟩

/-- A bipartition into two nonempty sides must have a minimal zero-sum subset meeting both. -/
private abbrev AtomConnected (S : Finset G) : Prop :=
  ∀ A B : Finset G, A.Nonempty → B.Nonempty → Disjoint A B → A∪B=S →
    ∃ T ⊆ S, Atom T ∧ ¬T⊆A ∧ ¬T⊆B

theorem reduce_to_connected (h : ∀ S : Finset G, 0 ∉ S → AtomConnected S → Sequenceable S) :
    ∀ S : Finset G, 0 ∉ S → Sequenceable S := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro h0
    by_cases hc : AtomConnected S
    · exact h _ h0 hc
    unfold AtomConnected at hc
    push Not at hc
    obtain ⟨A,B,hA,hB,hd,rfl,hat⟩ := hc
    have asub : A ⊂ A∪B := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,?_⟩
      intro he
      obtain ⟨x,hx⟩ := hB
      exact Finset.disjoint_right.mp hd hx (he ▸ Finset.mem_union_right A hx)
    have bsub : B ⊂ A∪B := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right,?_⟩
      intro he
      obtain ⟨x,hx⟩ := hA
      exact Finset.disjoint_left.mp hd hx (he ▸ Finset.mem_union_left B hx)
    apply union_sequenceable hd h0 (separated_of_monochromatic_atoms hd ?_)
      (ih _ asub (fun h => h0 (asub.subset h))) (ih _ bsub (fun h => h0 (bsub.subset h)))
    intro T ht ha
    specialize hat T ht ha
    tauto

/-- Only the nonempty partial sums are compared. -/
private abbrev WeakValid (l : List G) : Prop := ∀ i j : ℕ, 0 < i → i < j → j ≤ l.length →
  (l.take i).sum≠(l.take j).sum

theorem strong_of_zero_sum {l : List G} (h : WeakValid l) (hz : l.sum=0) : Valid l := by
  intro i j hij hj he
  by_cases hi : i=0
  · subst i
    refine ⟨rfl,?_⟩
    by_contra hn
    apply h j l.length hij (by omega) le_rfl
    simpa [hz] using he.symm
  · exact (h i j (by omega) hij hj he).elim

private theorem prefix_append_start (u v : List G) (s : ℕ) :
    pref (u++v) (u.length+s)=u.sum+pref v s := by
  simp [pref,List.take_append,List.take_of_length_le (show u.length≤u.length+s by omega)]

private theorem prefix_through (u v : List G) (x : G) (s : ℕ) :
    pref (u++x::v) (u.length+1+s)=u.sum+x+pref v s := by
  have he : u++x::v=(u++[x])++v := by simp
  rw [he,show u.length+1+s=(u++[x]).length+s by simp,prefix_append_start]
  simp

/-- Deleting any one edge of a simple zero-sum cycle gives a simple open path. -/
theorem cut_cycle {u v : List G} {x : G} (hv : Valid (u++x::v))
    (hz : (u++x::v).sum=0) :
    ∀ i j : ℕ, i < j → j≤(v++u).length → pref (v++u) i≠pref (v++u) j := by
  intro i j hij hj he
  simp only [List.length_append] at hj
  have hvv {i j : ℕ} (hij : i < j) (hj : j≤v.length) : pref v i≠pref v j := by
    intro he
    have q := hv (u.length+1+i) (u.length+1+j) (by omega)
      (by simp only [List.length_append,List.length_cons];omega)
      (by change pref _ _ = pref _ _;rw [prefix_through,prefix_through,he])
    omega
  have huu {r s : ℕ} (hrs : r<s) (hs : s≤u.length) : pref u r≠pref u s := by
    intro he
    have q := hv r s hrs (by simp;omega)
      (by simpa [List.take_append_of_le_length hs,List.take_append_of_le_length (Nat.le_trans hrs.le hs)] using he)
    simp only [List.length_append,List.length_cons] at q
    omega
  by_cases hjv : j≤v.length
  · apply hvv hij hjv
    simpa [pref,List.take_append_of_le_length hjv,List.take_append_of_le_length (Nat.le_trans hij.le hjv)] using he
  obtain ⟨s,rfl⟩ : ∃ s,j=v.length+s := ⟨j-v.length,by omega⟩
  rw [prefix_append_start] at he
  by_cases hiv : i≤v.length
  · have hs : s≤u.length := by omega
    have he' : pref v i=v.sum+pref u s := by simpa [pref,List.take_append_of_le_length hiv] using he
    have hsum : u.sum+x+v.sum=0 := by simpa [add_assoc] using hz
    have eq : pref (u++x::v) s = pref (u++x::v) (u.length+1+i) := by
      rw [prefix_through]
      change (List.take s (u++x::v)).sum = _
      rw [List.take_append_of_le_length hs,he',← add_assoc,hsum,zero_add]
    have q := hv s (u.length+1+i) (by omega) (by simp;omega) eq
    omega
  obtain ⟨r,rfl⟩ : ∃ r,i=v.length+r := ⟨i-v.length,by omega⟩
  rw [prefix_append_start] at he
  exact huu (by omega) (by omega) (add_left_cancel he)

private abbrev Weakly (S : Finset G) : Prop := ∃ l : List G, l.Nodup ∧ l.toFinset=S ∧ WeakValid l

theorem weak_of_sequenceable {S : Finset G} (h : Sequenceable S) : Weakly S := by
  obtain ⟨l,hl,rfl,hv⟩ := h
  refine ⟨l,hl,rfl,?_⟩
  intro i j hi hij hj he
  have hh := hv i j hij hj he
  omega

theorem sequenceable_of_weak_zero {S : Finset G} (hz : (∑ x ∈ S,x)=0)
    (h : Weakly S) : Sequenceable S := by
  obtain ⟨l,hl,rfl,hw⟩ := h
  have hlz : l.sum=0 := by simpa using (List.sum_toFinset id hl).symm.trans hz
  exact ⟨l,hl,rfl,strong_of_zero_sum hw hlz⟩

theorem delete_completion {S : Finset G} {x : G} (hx : x∉S)
    (hz : x+(∑ y ∈ S,y)=0) (h : Weakly (insert x S)) : Sequenceable S := by
  obtain ⟨l,hl,hS,hw⟩ := h
  have hxmem : x∈l := List.mem_toFinset.mp (hS ▸ Finset.mem_insert_self x S)
  obtain ⟨u,v,rfl,hux⟩ := List.eq_append_cons_of_mem hxmem
  have hvx : x∉v := (List.nodup_cons.mp (List.nodup_append.mp hl).2.1).1
  have z : (u++x::v).sum=0 := by
    have hh := List.sum_toFinset id hl
    have hsum : (∑ y ∈ (u++x::v).toFinset,y)=0 := by rw [hS,Finset.sum_insert hx];exact hz
    simpa using hh.symm.trans hsum
  refine ⟨v++u,List.nodup_append_comm.mpr ((List.Sublist.cons x (List.Sublist.refl v)).append_left u |>.nodup hl),?_,?_⟩
  · ext y
    have hy := Finset.ext_iff.mp hS y
    by_cases hxy : y=x
    · subst y;simp [hvx,hux,hx]
    · simpa [hxy,or_comm] using hy
  · intro i j hij hj he
    exact (cut_cycle (strong_of_zero_sum hw z) z i j hij hj he).elim

open scoped DirectSum
private theorem finite_model {G : Type} [AddCommGroup G] [AddGroup.FG G] (T : Finset G) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Finite Q) (f : G →+ Q), Set.InjOn f (T : Set G) := by
  classical
  obtain ⟨n,ι,I,p,hp,e,⟨E⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let : Fintype ι := I
  let D := ⨁ i : ι, ZMod (p i ^ e i)
  let (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let : Finite D := Finite.of_injective (fun z : D => (fun i => z i)) (by intro a b h;ext i;exact congrFun h i)
  let all : Finset ((G×G)× Fin n) := (T ×ˢ T) ×ˢ Finset.univ
  let diff (z : (G×G)× Fin n) := ((E z.1.2).1 z.2 - (E z.1.1).1 z.2).natAbs
  let B := all.sup diff
  let Q := (Fin n → ZMod (B+1)) × D
  let f : G →+ Q := {
    toFun := fun g => (fun i => ((E g).1 i : ZMod (B+1)), (E g).2)
    map_zero' := by ext <;> simp
    map_add' := by intro x y;ext <;> simp <;> rfl
  }
  refine ⟨Q,inferInstance,inferInstance,f,?_⟩
  intro x hx y hy he
  apply E.injective
  apply Prod.ext
  · ext i
    have hc : ((E x).1 i : ZMod (B+1)) = ((E y).1 i : ZMod (B+1)) := congrArg (fun z : Q => z.1 i) he
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc
    have hd' := Int.natAbs_dvd_natAbs.mpr hd
    by_contra hn
    have hpos : 0 < ((E y).1 i-(E x).1 i).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))
    have hlow := Nat.le_of_dvd hpos hd'
    have hmem : ((x,y),i)∈all := by simpa [all] using And.intro hx hy
    have hhigh : diff ((x,y),i)≤B := Finset.le_sup hmem
    change ((E y).1 i-(E x).1 i).natAbs≤B at hhigh
    simp at hlow
    omega
  · exact congrArg (fun z : Q => z.2) he


theorem lift_ordering {G Q : Type} [AddCommGroup G] [AddCommGroup Q] [DecidableEq G] [DecidableEq Q]
    {A : Finset G} (f : G →+ Q) (hinj : Set.InjOn f (A : Set G))
    (hseq : Sequenceable (A.image f)) : Sequenceable A := by
  classical
  obtain ⟨l,hl,hA,hv⟩ := hseq
  let g := Function.invFunOn f (A:Set G)
  have hg (x : G) (hx : x∈A) : g (f x)=x := hinj.leftInvOn_invFunOn hx
  have ha {y : Q} (hy : y∈l) : ∃ x∈A, f x=y := by
    exact Finset.mem_image.mp (hA ▸ List.mem_toFinset.mpr hy)
  have hfg {y : Q} (hy : y∈l) : f (g y)=y := by
    obtain ⟨x,hx,rfl⟩ := ha hy
    rw [hg x hx]
  have hmap : (l.map g).map f=l := by
    calc
      (l.map g).map f = l.map id := by rw [List.map_map];apply List.map_congr_left;intro y hy;exact hfg hy
      _ = l := List.map_id l
  refine ⟨l.map g,hl.map_on (by intro x hx y hy he;rw [← hfg hx,← hfg hy,he]),?_,?_⟩
  · ext x
    simp only [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨a,ha,rfl⟩ := ha hy
      rwa [hg a ha]
    · intro hx
      refine ⟨f x,?_,hg x hx⟩
      apply List.mem_toFinset.mp
      rw [hA]
      exact Finset.mem_image_of_mem f hx
  · intro i j hij hj he
    have hh := congrArg f he
    rw [map_list_sum,map_list_sum,List.map_take,List.map_take,hmap] at hh
    simpa using hv i j hij (by simpa using hj) hh

theorem image_ordering {G Q : Type} [AddCommGroup G] [AddCommGroup Q] [DecidableEq G] [DecidableEq Q]
    {A : Finset G} (f : G →+ Q) (hinj : Function.Injective f) (hseq : Sequenceable A) :
    Sequenceable (A.image f) := by
  obtain ⟨l,hl,rfl,hv⟩ := hseq
  refine ⟨l.map f,hl.map hinj,?_,?_⟩
  · ext; simp
  · intro i j hij hj he
    rw [← List.map_take,← List.map_take,← map_list_sum,← map_list_sum] at he
    simpa using hv i j hij (by simpa using hj) (hinj he)

theorem reduce_to_finite_groups
    (hall : ∀ (Q : Type) [AddCommGroup Q] [Finite Q] [DecidableEq Q]
      (T : Finset Q), 0∉T → Sequenceable T) :
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G), 0∉A → Sequenceable A := by
  classical
  intro G instG instD A hz
  let H := AddSubgroup.closure (A:Set G)
  let A' := A.preimage H.subtype Subtype.val_injective.injOn
  have HA : A'.image H.subtype=A := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_preimage (f:=H.subtype)).mp hy
    · intro hx
      refine Finset.mem_image.mpr ⟨⟨x,AddSubgroup.subset_closure hx⟩,?_,rfl⟩
      exact (Finset.mem_preimage (f:=H.subtype)).mpr hx
  rw [← HA]
  apply image_ordering H.subtype Subtype.val_injective
  let : AddGroup.FG H := AddGroup.closure_finset_fg A
  obtain ⟨Q,insQ,finQ,f,hF⟩ := finite_model (insert 0 A')
  apply lift_ordering f (hF.mono (by intro x hx; exact Finset.mem_insert_of_mem hx))
  apply hall Q
  intro h0
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h0
  have he' : f a=f 0 := by simpa using he
  have hz' := hF (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self 0 A') he'
  subst a
  exact hz ((Finset.mem_preimage (f:=H.subtype) (x:=(0:H))).mp ha)

/-- The possible thresholds for weak orderings of all large zero-free subsets of finite abelian groups. -/
private abbrev weakThresholds : Set ℕ := {N | ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G]
  (S : Finset G), 0∉S → N≤S.card → Weakly S}

/-- The minimum threshold in the large-set theorem of Nguyen, Tran and Vu. -/
private noncomputable abbrev weakCutoff : ℕ := sInf weakThresholds

/-- Costa, Della Fiore, Fontana and Vena, Theorems 1.4 and 1.5. -/
def H1 : Prop := ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G] (S : Finset G),
  0∉S → (S.card≤20 ∨ (S.card≤22 ∧ (∑ x ∈ S,x)=0)) → OMA.S_arxiv_2205_12017.Sequenceable S

/-- Theorem 1.5 of Nguyen, Tran and Vu applies to finite abelian groups, all sufficiently large subsets,
and distinct nonempty partial sums. -/
def H2 : Prop := ({N : ℕ | ∀ (Q : Type) [AddCommGroup Q] [Finite Q] [DecidableEq Q] (T : Finset Q),
    0∉T → N≤T.card → ∃ l : List Q, l.Nodup ∧ l.toFinset=T ∧
      ∀ i j : ℕ, 0 < i → i < j → j ≤ l.length → (l.take i).sum ≠ (l.take j).sum}).Nonempty

/-- Weak nonempty partial-sum ordering only for zero-sum sets in the finite cardinality gap. -/
def H3 : Prop := ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G] (S : Finset G),
  0∉S → 22<S.card → S.card < sInf {N : ℕ | ∀ (Q : Type) [AddCommGroup Q] [Finite Q] [DecidableEq Q] (T : Finset Q),
    0∉T → N≤T.card → ∃ l : List Q, l.Nodup ∧ l.toFinset=T ∧
      ∀ i j : ℕ, 0 < i → i < j → j ≤ l.length → (l.take i).sum ≠ (l.take j).sum} → (∑ x ∈ S,x)=0 →
    ∃ l : List G, l.Nodup ∧ l.toFinset=S ∧ ∀ i j : ℕ, 0 < i → i < j → j ≤ l.length →
      (l.take i).sum ≠ (l.take j).sum

/-- Connected nonzero-sum sets whose negative total already occurs as an element. -/
def H4 : Prop := ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G] (S : Finset G),
  0∉S → 20<S.card → (∀ A B : Finset G, A.Nonempty → B.Nonempty → Disjoint A B → A∪B=S →
    ∃ T ⊆ S, (T.Nonempty ∧ (∑ x ∈ T,x)=0 ∧ ∀ W ⊂ T, W.Nonempty → (∑ x ∈ W,x)≠0) ∧
      ¬T⊆A ∧ ¬T⊆B) → (∑ x ∈ S,x)≠0 → -(∑ x ∈ S,x)∈S → OMA.S_arxiv_2205_12017.Sequenceable S

theorem conditional_main (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S : Finset G), 0∉S → Sequenceable S := by
  apply reduce_to_finite_groups
  intro G instG finG instD
  have large : weakCutoff∈weakThresholds := Nat.sInf_mem h2
  have weak_zero (S : Finset G) (hz : 0∉S) (hs : (∑ x ∈ S,x)=0) : Weakly S := by
    by_cases hc : S.card≤22
    · exact weak_of_sequenceable (h1 G S hz (Or.inr ⟨hc,hs⟩))
    by_cases ht : weakCutoff≤S.card
    · exact large G S hz ht
    · exact h3 G S hz (by omega) (by change S.card < weakCutoff;omega) hs
  apply reduce_to_connected
  intro S hz hconn
  by_cases hc : S.card≤20
  · exact h1 G S hz (Or.inl hc)
  by_cases hsum : (∑ x ∈ S,x)=0
  · exact sequenceable_of_weak_zero hsum (weak_zero S hz hsum)
  by_cases hx : -(∑ x ∈ S,x)∈S
  · exact h4 G S hz (by omega) hconn hsum hx
  apply delete_completion hx (neg_add_cancel _)
  apply weak_zero
  · simp [hz,hsum]
  · rw [Finset.sum_insert hx];exact neg_add_cancel _

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2205_12017.main := by
  intro h1 h2 h3 h4
  exact conditional_main h1 h2 h3 h4

end OMA.R_arxiv_2205_12017_R2