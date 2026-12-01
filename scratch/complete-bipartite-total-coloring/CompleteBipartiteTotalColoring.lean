import FormalConjectures.Wikipedia.TotalColoringConjecture
import Mathlib.Algebra.Group.Fin.Basic

/-!
Sharp total chromatic numbers of complete bipartite graphs, as determined by
Behzad, Chartrand and Cooper, The Colour Numbers of Complete Graphs (1967).
The coloring and obstruction use the literal Formal Conjectures definition.
-/

namespace OMA.CompleteBipartiteTotalColoring

open SimpleGraph

abbrev G (m n : ℕ) := completeBipartiteGraph (Fin m) (Fin n)

local instance (m n : ℕ) : DecidableRel (G m n).Adj := fun u v =>
  inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))

private def edge {m n : ℕ} (i : Fin m) (j : Fin n) : (G m n).edgeSet :=
  ⟨s(Sum.inl i, Sum.inr j), (SimpleGraph.mem_edgeSet (G m n)).mpr (by simp [completeBipartiteGraph])⟩

private theorem edge_inj {m n : ℕ} {i i' : Fin m} {j j' : Fin n}
    (h : edge i j = edge i' j') : i = i' ∧ j = j' := by
  have he := Sym2.eq_iff.mp (congrArg Subtype.val h)
  simpa using he

private theorem left_mem {m n : ℕ} (i : Fin m) (j : Fin n) :
    Sum.inl i ∈ (edge i j : Sym2 (Fin m ⊕ Fin n)) := Sym2.mem_iff.mpr (Or.inl rfl)

private theorem right_mem {m n : ℕ} (i : Fin m) (j : Fin n) :
    Sum.inr j ∈ (edge i j : Sym2 (Fin m ⊕ Fin n)) := Sym2.mem_iff.mpr (Or.inr rfl)

private theorem edge_surj {m n : ℕ} (e : (G m n).edgeSet) :
    ∃ (i : Fin m) (j : Fin n), edge i j = e := by
  have hex : ∃ a b, s(a,b) = e.val :=
    e.val.inductionOn (fun a b => ⟨a,b,rfl⟩)
  obtain ⟨a,b,h⟩ := hex
  have hadj : (G m n).Adj a b := by
    apply (SimpleGraph.mem_edgeSet (G m n)).mp
    rw [h]
    exact e.property
  cases a with
  | inl i =>
    cases b with
    | inl i' => simp [completeBipartiteGraph] at hadj
    | inr j => exact ⟨i,j, Subtype.ext h⟩
  | inr j =>
    cases b with
    | inl i => exact ⟨i,j, Subtype.ext ((Sym2.eq_swap).trans h)⟩
    | inr j' => simp [completeBipartiteGraph] at hadj

private noncomputable def ends {m n : ℕ} : (G m n).edgeSet ≃ Fin m × Fin n :=
  (Equiv.ofBijective (fun p : Fin m × Fin n => edge p.1 p.2)
    ⟨fun _ _ h => Prod.ext (edge_inj h).1 (edge_inj h).2,
      fun e => by obtain ⟨i,j,h⟩ := edge_surj e; exact ⟨(i,j),h⟩⟩).symm

@[simp] private theorem ends_edge {m n : ℕ} (i : Fin m) (j : Fin n) :
    ends (edge i j) = (i,j) :=
  (Equiv.symm_apply_apply (Equiv.ofBijective _ _) (i,j))

/-- A total coloring of a complete bipartite graph as a rectangular table. -/
structure Table (m n : ℕ) (C : Type*) where
  left : Fin m → C
  right : Fin n → C
  pair : Fin m → Fin n → C
  proper : ∀ i j, left i ≠ right j
  rows : ∀ i, Function.Injective (pair i)
  cols : ∀ j, Function.Injective (fun i => pair i j)
  leftInc : ∀ i j, left i ≠ pair i j
  rightInc : ∀ i j, right j ≠ pair i j

private def Table.ofColoring {m n : ℕ} {C : Type*}
    (c : ((Fin m ⊕ Fin n) ⊕ (G m n).edgeSet) → C)
    (hc : (G m n).IsTotalColoring c) : Table m n C where
  left i := c (Sum.inl (Sum.inl i))
  right j := c (Sum.inl (Sum.inr j))
  pair i j := c (Sum.inr (edge i j))
  proper i j := hc.1 _ _ (by simp [completeBipartiteGraph])
  rows i j j' he := by
    by_contra hn
    exact hc.2.1 _ _ (fun h => hn (edge_inj h).2) ⟨_,left_mem i j,left_mem i j'⟩ he
  cols j i i' he := by
    by_contra hn
    exact hc.2.1 _ _ (fun h => hn (edge_inj h).1) ⟨_,right_mem i j,right_mem i' j⟩ he
  leftInc i j := hc.2.2 _ _ (left_mem i j)
  rightInc i j := hc.2.2 _ _ (right_mem i j)

private theorem Table.colorable {m n k : ℕ} (t : Table m n (Fin k)) :
    (G m n).TotalColorable k := by
  classical
  let c : ((Fin m ⊕ Fin n) ⊕ (G m n).edgeSet) → Fin k :=
    Sum.elim (Sum.elim t.left t.right) (fun e => t.pair (ends e).1 (ends e).2)
  have hcEdge (i : Fin m) (j : Fin n) : c (Sum.inr (edge i j)) = t.pair i j := by
    simp [c]
  refine ⟨c, ?_, ?_, ?_⟩
  · intro a b hab
    rcases a with i | j <;> rcases b with i' | j'
    · simp [completeBipartiteGraph] at hab
    · exact t.proper i j'
    · exact (t.proper i' j).symm
    · simp [completeBipartiteGraph] at hab
  · intro e f hef hshare he
    obtain ⟨i,j,rfl⟩ := edge_surj e
    obtain ⟨i',j',rfl⟩ := edge_surj f
    rw [hcEdge,hcEdge] at he
    obtain ⟨v,hv,hv'⟩ := hshare
    simp only [edge, Sym2.mem_iff] at hv hv'
    rcases hv with hi | hj
    · subst v
      have ei : i = i' := by simpa using hv'
      subst i'
      have ej := t.rows i he
      subst j'
      exact hef rfl
    · subst v
      have ej : j = j' := by simpa using hv'
      subst j'
      have ei := t.cols j he
      subst i'
      exact hef rfl
  · intro v e hv
    obtain ⟨i,j,rfl⟩ := edge_surj e
    rw [hcEdge]
    simp only [edge, Sym2.mem_iff] at hv
    obtain rfl | rfl := hv
    · exact t.leftInc i j
    · exact t.rightInc i j

private theorem palette_inj {A C : Type*} (a : C) (f : A → C)
    (hf : Function.Injective f) (hn : ∀ v, a ≠ f v) :
    Function.Injective (Sum.elim (fun _ : Unit => a) f) := by
  intro u v huv
  rcases u with ⟨⟩ | x <;> rcases v with ⟨⟩ | y
  · rfl
  · exact (hn y huv).elim
  · exact (hn x huv.symm).elim
  · exact congrArg Sum.inr (hf huv)

private theorem mplus_lower {m n k : ℕ} (hn : 0 < n) (t : Table m n (Fin k)) :
    m+1 ≤ k := by
  let j₀ : Fin n := ⟨0,hn⟩
  have h := Fintype.card_le_of_injective _
    (palette_inj (t.right j₀) (fun i => t.pair i j₀) (t.cols _) (fun i => t.rightInc i _))
  simpa [Nat.add_comm] using h

private theorem nplus_lower {m n k : ℕ} (hm : 0 < m) (t : Table m n (Fin k)) :
    n+1 ≤ k := by
  let i₀ : Fin m := ⟨0,hm⟩
  have h := Fintype.card_le_of_injective _
    (palette_inj (t.left i₀) (t.pair i₀) (t.rows _) (t.leftInc _))
  simpa [Nat.add_comm] using h

private theorem no_balanced_table {n : ℕ} (hn : 0 < n) :
    Table n n (Fin (n+1)) → False := by
  intro t
  classical
  let i₀ : Fin n := ⟨0,hn⟩
  have hx (j : Fin n) : ∃ i : Fin n, t.pair i j = t.left i₀ := by
    let f : Unit ⊕ Fin n → Fin (n+1) :=
      Sum.elim (fun _ => t.right j) (fun i => t.pair i j)
    have hf : Function.Injective f :=
      palette_inj (t.right j) (fun i => t.pair i j) (t.cols _) (fun i => t.rightInc i _)
    have hs : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by simp [Nat.add_comm]⟩).2
    obtain ⟨i,hi⟩ := hs (t.left i₀)
    rcases i with ⟨⟩ | i
    · exact False.elim (t.proper i₀ j hi.symm)
    · exact ⟨i,hi⟩
  choose v hv using hx
  have v_inj : Function.Injective v := by
    intro j j' h
    apply t.rows (v j)
    calc
      t.pair (v j) j = t.left i₀ := hv j
      _ = t.pair (v j') j' := (hv j').symm
      _ = t.pair (v j) j' := by rw [h]
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective v_inj i₀
  exact t.leftInc i₀ j (hj ▸ hv j).symm

private theorem totalColorable_at_minimum (m n : ℕ) :
    (G m n).TotalColorable (G m n).totalChromaticNumber := by
  classical
  change sInf {k | (G m n).TotalColorable k} ∈ {k | (G m n).TotalColorable k}
  apply Nat.sInf_mem
  exact ⟨_,(G m n).totalColorable_card_add_card⟩

private theorem balanced_upper {n : ℕ} (hn : 0 < n) :
    (G n n).TotalColorable (n+2) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let emb : Fin n → Fin (n+2) := Fin.castLE (by omega)
  have emb_inj : Function.Injective emb := Fin.castLE_injective _
  let a : Fin (n+2) := ⟨n, by omega⟩
  let b : Fin (n+2) := ⟨n+1, by omega⟩
  apply Table.colorable
  refine ⟨fun _ => a,fun _ => b,fun i j => emb (i+j),?_,?_,?_,?_,?_⟩
  · intro _ _ he
    have := congrArg Fin.val he
    dsimp [a,b] at this
    omega
  · intro i j j' h
    exact add_left_cancel (emb_inj h)
  · intro j i i' h
    exact add_right_cancel (emb_inj h)
  · intro i j he
    have h := show n = (i+j).val from congrArg Fin.val he
    exact (Nat.ne_of_gt (i+j).isLt) h
  · intro i j he
    have h := show n+1 = (i+j).val from congrArg Fin.val he
    have hlt := (i+j).isLt
    omega

private theorem unequal_upper {m n : ℕ} (hmn : m < n) :
    (G m n).TotalColorable (n+1) := by
  let _ : NeZero n := ⟨by omega⟩
  let emb : Fin n → Fin (n+1) := Fin.castLE (by omega)
  have emb_inj : Function.Injective emb := Fin.castLE_injective _
  let row : Fin m → Fin n := Fin.castLE hmn.le
  have row_inj : Function.Injective row := Fin.castLE_injective _
  let absent : Fin n := ⟨m,hmn⟩
  let a : Fin (n+1) := ⟨n, by omega⟩
  have extra (v : Fin n) : a ≠ emb v := fun h =>
    (Nat.ne_of_gt v.isLt) (show n = v.val from congrArg Fin.val h)
  apply Table.colorable
  refine ⟨fun _ => a,fun j => emb (absent+j),fun i j => emb (row i+j),
    fun _ j => extra _,?_,?_,fun i j => extra _,?_⟩
  · intro i j j' h
    exact add_left_cancel (emb_inj h)
  · intro j i i' h
    exact row_inj (add_right_cancel (emb_inj h))
  · intro i j h
    have he := add_right_cancel (emb_inj h)
    have hval : m = i.val := congrArg Fin.val he
    exact (Nat.ne_of_gt i.isLt) hval

/-- Balanced nonempty complete bipartite graphs require exactly n+2 colors. -/
theorem balanced_exact {n : ℕ} (hn : 0 < n) :
    (G n n).totalChromaticNumber = n+2 := by
  apply le_antisymm (Nat.sInf_le (balanced_upper hn))
  by_contra! h
  have hcol := totalColorable_at_minimum n n
  obtain ⟨c,hc⟩ := hcol
  have hb := nplus_lower hn (Table.ofColoring c hc)
  have hup : (G n n).totalChromaticNumber ≤ n+1 := Nat.le_of_lt_succ h
  have he := le_antisymm hup hb
  have hc' : (G n n).TotalColorable (n+1) := he ▸ totalColorable_at_minimum n n
  obtain ⟨f,hf⟩ := hc'
  exact no_balanced_table hn (Table.ofColoring f hf)

/-- In an unbalanced complete bipartite graph the larger side supplies n
different edge colors and one vertex color, and this many colors suffice. -/
theorem unequal_exact {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    (G m n).totalChromaticNumber = n+1 := by
  apply le_antisymm (Nat.sInf_le (unequal_upper hmn))
  obtain ⟨c,hc⟩ := totalColorable_at_minimum m n
  exact nplus_lower hm (Table.ofColoring c hc)

private def Table.swap {m n : ℕ} {C : Type*} (t : Table m n C) : Table n m C where
  left := t.right
  right := t.left
  pair j i := t.pair i j
  proper j i := (t.proper i j).symm
  rows := t.cols
  cols := t.rows
  leftInc j i := t.rightInc i j
  rightInc j i := t.leftInc i j

private theorem colorable_swap {m n k : ℕ} (h : (G m n).TotalColorable k) :
    (G n m).TotalColorable k := by
  obtain ⟨c,hc⟩ := h
  exact (Table.ofColoring c hc).swap.colorable

theorem unequal_exact_reversed {m n : ℕ} (hn : 0 < n) (hnm : n < m) :
    (G m n).totalChromaticNumber = m+1 := by
  apply le_antisymm (Nat.sInf_le (colorable_swap (unequal_upper hnm)))
  obtain ⟨c,hc⟩ := totalColorable_at_minimum m n
  exact mplus_lower hn (Table.ofColoring c hc)

private theorem degree_left {m n : ℕ} (i : Fin m) : (G m n).degree (Sum.inl i) = n := by
  let f (j : Fin n) : (G m n).neighborSet (Sum.inl i) :=
    ⟨Sum.inr j, by simp [SimpleGraph.neighborSet,completeBipartiteGraph]⟩
  have fi : Function.Injective f := by
    intro j j' h
    exact Sum.inr.inj (congrArg Subtype.val h)
  have fs : Function.Surjective f := by
    rintro ⟨v,hv⟩
    rcases v with v | j
    · simp [SimpleGraph.neighborSet,completeBipartiteGraph] at hv
    · exact ⟨j,rfl⟩
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  simpa using Fintype.card_congr (Equiv.ofBijective f ⟨fi,fs⟩).symm

private theorem degree_right {m n : ℕ} (j : Fin n) : (G m n).degree (Sum.inr j) = m := by
  let f (i : Fin m) : (G m n).neighborSet (Sum.inr j) :=
    ⟨Sum.inl i, by simp [SimpleGraph.neighborSet,completeBipartiteGraph]⟩
  have fi : Function.Injective f := by
    intro i i' h
    exact Sum.inl.inj (congrArg Subtype.val h)
  have fs : Function.Surjective f := by
    rintro ⟨v,hv⟩
    rcases v with i | v
    · exact ⟨i,rfl⟩
    · simp [SimpleGraph.neighborSet,completeBipartiteGraph] at hv
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  simpa using Fintype.card_congr (Equiv.ofBijective f ⟨fi,fs⟩).symm

theorem maxDegree_exact {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (G m n).maxDegree = max m n := by
  apply le_antisymm
  · apply (G m n).maxDegree_le_of_forall_degree_le
    rintro (i | j)
    · rw [degree_left]
      exact le_max_right _ _
    · rw [degree_right]
      exact le_max_left _ _
  · apply max_le
    · exact (degree_right (m := m) (⟨0,hn⟩ : Fin n)).symm.trans_le
        ((G m n).degree_le_maxDegree _)
    · exact (degree_left (n := n) (⟨0,hm⟩ : Fin m)).symm.trans_le
        ((G m n).degree_le_maxDegree _)

/-- The sharp total chromatic number when both parts are nonempty. -/
theorem exact_degree {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (G m n).totalChromaticNumber = (G m n).maxDegree + (if m=n then 2 else 1) := by
  rw [maxDegree_exact hm hn]
  rcases lt_trichotomy m n with h | rfl | h
  · rw [unequal_exact hm h, max_eq_right h.le, if_neg h.ne]
  · simp [balanced_exact hn]
  · rw [unequal_exact_reversed hn h, max_eq_left h.le, if_neg h.ne']

/-- The additive constant in the catalogue's uniform bound must be at least two. -/
theorem universal_constant_lower {C : ℕ}
    (h : ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      H.totalChromaticNumber ≤ H.maxDegree+C) :
    2 ≤ C := by
  have hb := h (G 1 1)
  rw [exact_degree (by decide : 0 < 1) (by decide : 0 < 1), if_pos rfl] at hb
  omega

/-- For an edgeless graph, the only required color is a vertex color, if there is a vertex. -/
theorem edgeless_exact {V : Type*} [Decidable (Nonempty V)] (H : SimpleGraph V) (hne : ∀ u v, ¬ H.Adj u v) :
    H.totalChromaticNumber = if Nonempty V then 1 else 0 := by
  classical
  have he (e : H.edgeSet) : False := by
    have empty : ∀ x : Sym2 V, x ∉ H.edgeSet := fun x =>
      x.inductionOn fun u v h => hne u v ((SimpleGraph.mem_edgeSet H).mp h)
    exact empty e.val e.property
  have upper : H.TotalColorable 1 := by
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro u v h
      exact False.elim (hne u v h)
    · intro e _ _ _
      exact False.elim (he e)
    · intro _ e _
      exact False.elim (he e)
  by_cases hv : Nonempty V
  · rw [if_pos hv]
    apply le_antisymm (Nat.sInf_le upper)
    have hmin : H.TotalColorable H.totalChromaticNumber := by
      change sInf {k | H.TotalColorable k} ∈ {k | H.TotalColorable k}
      exact Nat.sInf_mem ⟨1,upper⟩
    obtain ⟨c,_⟩ := hmin
    obtain ⟨v⟩ := hv
    have hp := (c (Sum.inl v)).isLt
    exact Nat.one_le_of_lt ((Nat.zero_le _).trans_lt hp)
  · rw [if_neg hv]
    have empty : H.TotalColorable 0 := by
      let f : V ⊕ H.edgeSet → Fin 0 := Sum.elim (fun v => (hv ⟨v⟩).elim) (fun e => (he e).elim)
      refine ⟨f, ?_, ?_, ?_⟩
      · intro u
        exact (hv ⟨u⟩).elim
      · intro e
        exact (he e).elim
      · intro _
        exact fun e => (he e).elim
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le empty)

/-- The formula for complete bipartite graphs, including empty parts. -/
theorem all_orders (m n : ℕ) :
    (G m n).totalChromaticNumber =
      if m=0 ∨ n=0 then (if m+n=0 then 0 else 1)
      else max m n + (if m=n then 2 else 1) := by
  classical
  by_cases h : m=0 ∨ n=0
  · rw [if_pos h]
    have he (u v : Fin m ⊕ Fin n) : ¬ (G m n).Adj u v := by
      rcases h with rfl | rfl
      · rcases u with u | u
        · exact Fin.elim0 u
        · rcases v with v | v
          · exact Fin.elim0 v
          · simp [completeBipartiteGraph]
      · rcases u with u | u
        · rcases v with v | v
          · simp [completeBipartiteGraph]
          · exact Fin.elim0 v
        · exact Fin.elim0 u
    rw [edgeless_exact (G m n) he]
    have hn : Nonempty (Fin m ⊕ Fin n) ↔ m+n ≠ 0 := by
      rw [← Fintype.card_pos_iff, Fintype.card_sum, Fintype.card_fin,Fintype.card_fin]
      omega
    by_cases hz : m+n=0
    · rw [if_neg (fun h => hn.mp h hz), if_pos hz]
    · rw [if_pos (hn.mpr hz), if_neg hz]
  · have hm : 0 < m := by omega
    have hn : 0 < n := by omega
    rw [if_neg h,exact_degree hm hn,maxDegree_exact hm hn]

end OMA.CompleteBipartiteTotalColoring

#print axioms OMA.CompleteBipartiteTotalColoring.balanced_exact
#print axioms OMA.CompleteBipartiteTotalColoring.unequal_exact

#print axioms OMA.CompleteBipartiteTotalColoring.exact_degree
#print axioms OMA.CompleteBipartiteTotalColoring.universal_constant_lower

#print axioms OMA.CompleteBipartiteTotalColoring.all_orders

