import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2
import Mathlib

/-!
Finite permutation counting for the first-moment total-colouring argument
of McDiarmid and Reed, On Total Colorings of Graphs (1993),
https://doi.org/10.1006/jctb.1993.1011.
The last theorem uses @justusklocke-cloud's recolouring transfer
(https://github.com/lefttosolve2/open-math-agents/pull/22819).
Its Vizing hypothesis is supplied by the checked proof in
https://github.com/lefttosolve2/open-math-agents/pull/27469
(@grp06, adapting Juan Pablo Traverso Gianini's Lean Pool proof).
A prescribed set of t neighbours agrees with the incident edge labels for
at most (q-t)! palette permutations. All counts below are exact naturals.
-/

namespace OMA.MolloyReedPermutation

open Finset
open scoped BigOperators Nat

noncomputable section

def agreeingPerms {α β : Type*} [Fintype β] (s : Finset α)
    (source target : α → β) : Finset (Equiv.Perm β) := by
  classical
  exact univ.filter (fun π => ∀ x ∈ s, π (source x) = target x)

private theorem mem_agreeingPerms {α β : Type*} [Fintype β] {s : Finset α}
    {source target : α → β} {π : Equiv.Perm β} :
    π ∈ agreeingPerms s source target ↔ ∀ x ∈ s, π (source x) = target x := by
  classical
  simp [agreeingPerms]

/-- At most (q - t)! permutations realize t prescribed agreements
with pairwise distinct targets. Impossible agreements contribute zero. -/
theorem card_agreeingPerms_le {α β : Type*} [Fintype β] (s : Finset α)
    (source target : α → β) (htarget : Set.InjOn target (s : Set α)) :
    (agreeingPerms s source target).card ≤ (Fintype.card β - s.card)! := by
  classical
  let P := agreeingPerms s source target
  by_cases h : P.Nonempty
  · obtain ⟨p₀,h₀⟩ := h
    let D := s.image target
    have hc : D.card = s.card := card_image_of_injOn htarget
    let fix (p : P) : Equiv.Perm β := p₀.symm.trans p.val
    have fixed (p : P) (y : β) (hy : y ∈ D) : fix p y = y := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have e₀ := (mem_agreeingPerms.mp h₀) x hx
      have ep := (mem_agreeingPerms.mp p.property) x hx
      change p.val (p₀.symm (target x)) = target x
      rw [← e₀, Equiv.symm_apply_apply, e₀, ep]
    have cstable (p : P) (y : β) : fix p y ∉ D ↔ y ∉ D := by
      constructor
      · intro hnot hy
        apply hnot
        rw [fixed p y hy]
        exact hy
      · intro hy hy'
        have e : y = fix p y := (fix p).injective (fixed p _ hy').symm
        exact hy (e.symm ▸ hy')
    let restr (p : P) : Equiv.Perm {y : β // y ∉ D} :=
      (fix p).subtypePerm (cstable p)
    have hrestr : Function.Injective restr := by
      intro p q hpq
      apply Subtype.ext
      ext z
      let y := p₀ z
      have hfix : fix p y = fix q y := by
        by_cases hy : y ∈ D
        · rw [fixed p y hy, fixed q y hy]
        · exact congrArg (fun r : Equiv.Perm {y : β // y ∉ D} => (r ⟨y,hy⟩).val) hpq
      change p.val (p₀.symm (p₀ z)) = q.val (p₀.symm (p₀ z)) at hfix
      simpa using hfix
    have hle := Fintype.card_le_of_injective restr hrestr
    rw [Fintype.card_coe,Fintype.card_perm,Fintype.card_subtype_compl,
      Fintype.card_coe,hc] at hle
    exact hle
  · have hP : P = ∅ := not_nonempty_iff_eq_empty.mp h
    change P.card ≤ _
    rw [hP,card_empty]
    exact Nat.zero_le _


/-- If the sum of the binomial witness counts times (q-t)! is below q!,
one palette permutation avoids t local agreements at every test. -/
theorem exists_perm_small_local_agreement_of_sum {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq C] (near : V → Finset V) (color : V → C) (target : V → V → C)
    (hinj : ∀ v, Set.InjOn (target v) (near v : Set V))
    {t : ℕ}
    (ht : (∑ v, (near v).card.choose t) * (Fintype.card C-t)! < (Fintype.card C)!) :
    ∃ π : Equiv.Perm C, ∀ v,
      ((near v).filter (fun u => π (color u) = target v u)).card < t := by
  classical
  let q := Fintype.card C
  let block (v : V) :=
    ((near v).powersetCard t).biUnion (fun s => agreeingPerms s color (target v))
  have hblock (v : V) : (block v).card ≤ (near v).card.choose t * (q-t)! := by
    have hcount s (hs : s ∈ (near v).powersetCard t) :
        (agreeingPerms s color (target v)).card ≤ (q-t)! := by
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
      rw [← hcard]
      exact card_agreeingPerms_le s color (target v) ((hinj v).mono (by exact_mod_cast hsub))
    calc
      _ ≤ ∑ s ∈ (near v).powersetCard t, (agreeingPerms s color (target v)).card := card_biUnion_le
      _ ≤ ∑ _s ∈ (near v).powersetCard t, (q-t)! := sum_le_sum hcount
      _ = _ := by simp [sum_const,card_powersetCard]
  let bad : Finset (Equiv.Perm C) := (univ : Finset V).biUnion block
  have hbad : bad.card ≤ (∑ v, (near v).card.choose t) * (q-t)! := by
    calc
      _ ≤ ∑ v, (block v).card := card_biUnion_le
      _ ≤ ∑ v, (near v).card.choose t * (q-t)! := sum_le_sum (fun v _ => hblock v)
      _ = _ := (sum_mul _ _ _).symm
  have hstrict : bad.card < (univ : Finset (Equiv.Perm C)).card := by
    rw [card_univ,Fintype.card_perm]
    exact hbad.trans_lt ht
  obtain ⟨π,_,hπ⟩ := exists_mem_notMem_of_card_lt_card hstrict
  refine ⟨π,fun v => ?_⟩
  by_contra hv
  obtain ⟨s,hsub,hcard⟩ := exists_subset_card_eq (not_lt.mp hv)
  have hs : s ∈ (near v).powersetCard t :=
    mem_powersetCard.mpr ⟨hsub.trans (filter_subset _ _),hcard⟩
  apply hπ
  exact mem_biUnion.mpr ⟨v,mem_univ _,mem_biUnion.mpr ⟨s,hs,
    mem_agreeingPerms.mpr (fun x hx => (mem_filter.mp (hsub hx)).2)⟩⟩

private theorem choose_lt_of_lt {a q t : ℕ} (ha : a < q) (ht : 0 < t) (htq : t ≤ q) :
    a.choose t < q.choose t := by
  cases q with
  | zero => omega
  | succ q =>
    cases t with
    | zero => omega
    | succ t =>
      rw [Nat.choose_succ_succ]
      have hp := Nat.choose_pos (show t ≤ q by omega)
      have hm : a.choose (t+1) ≤ q.choose (t+1) :=
        Nat.choose_mono (t+1) (show a ≤ q by omega)
      change a.choose t.succ ≤ q.choose t.succ at hm
      change a.choose t.succ < q.choose t + q.choose t.succ
      omega

/-- A palette permutation with fewer than t local agreements at every
test when there are at most t! tests and the local lists are smaller than
the palette. -/
theorem exists_perm_small_local_agreement {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq C] (near : V → Finset V) (color : V → C) (target : V → V → C)
    (hinj : ∀ v, Set.InjOn (target v) (near v : Set V))
    (hnear : ∀ v, (near v).card < Fintype.card C)
    {t : ℕ} (htpos : 0 < t) (ht : Fintype.card V ≤ t !) :
    ∃ π : Equiv.Perm C, ∀ v,
      ((near v).filter (fun u => π (color u) = target v u)).card < t := by
  classical
  by_cases hv : Nonempty V
  · obtain ⟨v₀⟩ := hv
    let q := Fintype.card C
    by_cases hq : t ≤ q
    · apply exists_perm_small_local_agreement_of_sum near color target hinj
      have hsum : (∑ v, (near v).card.choose t) < Fintype.card V * q.choose t := by
        have hlt : ∀ v, (near v).card.choose t < q.choose t := fun v =>
          choose_lt_of_lt (hnear v) htpos hq
        calc
          _ < ∑ _v : V, q.choose t := sum_lt_sum (fun v _ => (hlt v).le)
            ⟨v₀,mem_univ _,hlt v₀⟩
          _ = _ := by simp [sum_const]
      have hfact : q.choose t * (q-t)! * t ! = q ! := by
        rw [Nat.mul_right_comm,Nat.choose_mul_factorial_mul_factorial hq]
      have hmul :
          (∑ v, (near v).card.choose t) * (q-t)! * t ! < q ! * t ! := by
        calc
          _ < Fintype.card V * q.choose t * (q-t)! * t ! :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hsum (Nat.factorial_pos _))
              (Nat.factorial_pos _)
          _ = Fintype.card V * q ! := by rw [Nat.mul_assoc,Nat.mul_assoc,← Nat.mul_assoc (q.choose t),hfact]
          _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right (q !) ht
      exact Nat.lt_of_mul_lt_mul_right hmul
    · refine ⟨Equiv.refl _,fun v => ?_⟩
      exact ((card_filter_le _ _).trans_lt (hnear v)).trans (by omega)
  · exact ⟨Equiv.refl _,fun v => (hv ⟨v⟩).elim⟩

open SimpleGraph

/-- Fixed-edge-coloring version of the finite-order warm-up.
The vertex palette stays unchanged and every vertex meets at most t
reject edges when |V| ≤ t!. -/
theorem exists_vertex_coloring_few_rejects {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q t : ℕ} (hq : G.maxDegree < q)
    (e : G.edgeSet → Fin q)
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) →
      e a ≠ e b)
    (c : V → Fin q) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (htpos : 0 < t) (ht : Fintype.card V ≤ t !) :
    ∃ c' : V → Fin q, (∀ u v, G.Adj u v → c' u ≠ c' v) ∧
      ∀ u, {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet,
        ∃ v ∈ a, c' v = e ⟨a,ha⟩}.ncard ≤ t := by
  classical
  let label (u v : V) : Fin q :=
    if h : G.Adj u v then e ⟨s(u,v),G.mem_edgeSet.mpr h⟩ else ⟨0,(Nat.zero_le _).trans_lt hq⟩
  have adj_label {u v : V} (h : G.Adj u v) :
      label u v = e ⟨s(u,v),G.mem_edgeSet.mpr h⟩ := dif_pos h
  have hlabel (u : V) : Set.InjOn (label u) (G.neighborFinset u : Set V) := by
    intro v hv w hw heq
    have hv' : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    have hw' : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    rw [adj_label hv',adj_label hw'] at heq
    by_contra hvw
    apply he _ _ _ ⟨u,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩ heq
    intro h
    have h' : s(u,v) = s(u,w) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp h' with ⟨_,h''⟩ | ⟨h₁,h₂⟩
    · exact hvw h''
    · exact hvw (h₂.trans h₁)
  have hnear (u : V) : (G.neighborFinset u).card < Fintype.card (Fin q) := by
    rw [Fintype.card_fin,G.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree u).trans_lt hq
  obtain ⟨π,hπ⟩ := exists_perm_small_local_agreement (fun u => G.neighborFinset u) c label
    hlabel hnear htpos ht
  let c' := π ∘ c
  refine ⟨c',fun u v huv => fun h => hc u v huv (π.injective h),?_⟩
  intro u
  let incoming := (G.neighborFinset u).filter (fun v => c' v = label u v)
  let outgoing := (G.neighborFinset u).filter (fun v => c' u = label u v)
  let proposed := (incoming ∪ outgoing).image (fun v => s(u,v))
  have hinc : incoming.card < t := hπ u
  have hout : outgoing.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro v hv w hw
    have hv' := Finset.mem_filter.mp hv
    have hw' := Finset.mem_filter.mp hw
    exact hlabel u hv'.1 hw'.1 (hv'.2.symm.trans hw'.2)
  have hsub : {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet,
      ∃ v ∈ a, c' v = e ⟨a,ha⟩} ⊆ (proposed : Set (Sym2 V)) := by
    intro a ha
    obtain ⟨hu,he',v,hv,heq⟩ := ha
    obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hu
    have huv : G.Adj u w := G.mem_edgeSet.mp he'
    have hw : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr huv
    have hep : e ⟨s(u,w),he'⟩ = label u w := (adj_label huv).symm
    rw [hep] at heq
    apply Finset.mem_image.mpr
    refine ⟨w,Finset.mem_union.mpr ?_,rfl⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Or.inr (Finset.mem_filter.mpr ⟨hw,heq⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hw,heq⟩)
  have hbound := Set.ncard_le_ncard hsub (Finset.finite_toSet proposed)
  rw [Set.ncard_coe_finset] at hbound
  refine hbound.trans ?_
  have hcard : proposed.card ≤ incoming.card + outgoing.card :=
    Finset.card_image_le.trans (Finset.card_union_le _ _)
  omega


/-- Finite-order total-colouring bound. When |V| ≤ t!, the given edge
colouring can be repaired with at most t+1 new edge colours. -/
theorem totalChromaticNumber_le_of_factorial
    (vizing : OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2.H1)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : Fintype.card V ≤ t !) :
    G.totalChromaticNumber ≤ G.maxDegree + t + 2 := by
  by_cases ht0 : t = 0
  · subst t
    have hcV : Fintype.card V ≤ 1 := ht
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcV
    have hEmpty : IsEmpty G.edgeSet := ⟨fun a => by
      obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective a.val
      change s(u,v) = (a : Sym2 V) at he
      have ha : s(u,v) ∈ G.edgeSet := by rw [he]; exact a.property
      exact G.ne_of_adj (G.mem_edgeSet.mp ha) (@Subsingleton.elim V hsub u v)⟩
    have hle := G.totalChromaticNumber_le_card_add_card
    rw [Fintype.card_eq_zero_iff.mpr hEmpty] at hle
    omega
  · obtain ⟨e,he⟩ := vizing G
    obtain ⟨c,hc⟩ := MolloyReedTransfer.exists_vertex_coloring_of_maxDegree_lt G
      (Nat.lt_succ_self G.maxDegree)
    obtain ⟨c',hc',hB⟩ := exists_vertex_coloring_few_rejects G
      (Nat.lt_succ_self G.maxDegree) e he c hc (Nat.zero_lt_of_ne_zero ht0) ht
    have hh := OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2.finishColoring
      vizing G e he c' hc' hB
    have hle : G.totalChromaticNumber ≤ G.maxDegree + 1 + (t+1) := Nat.sInf_le hh
    omega

end

end OMA.MolloyReedPermutation

#print axioms OMA.MolloyReedPermutation.exists_perm_small_local_agreement

#print axioms OMA.MolloyReedPermutation.exists_vertex_coloring_few_rejects
#print axioms OMA.MolloyReedPermutation.totalChromaticNumber_le_of_factorial
