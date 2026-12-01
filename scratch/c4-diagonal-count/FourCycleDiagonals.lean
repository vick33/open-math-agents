import Mathlib

/-!
Count literal four-cycle subgraphs by their two unordered opposite pairs.
-/

namespace OMA.FourCycleDiagonals

open SimpleGraph

variable {V : Type} [DecidableEq V]

@[ext] structure Diagonals (G : SimpleGraph V) where
  left : Finset V
  right : Finset V
  left_two : left.card=2
  right_two : right.card=2
  across : ∀ x∈left, ∀ y∈right, G.Adj x y

namespace Diagonals

variable {G : SimpleGraph V}

omit [DecidableEq V] in
theorem disjoint (d : Diagonals G) : Disjoint d.left d.right :=
  Finset.disjoint_left.mpr fun x hx hy => (d.across x hx x hy).ne rfl

def swap (d : Diagonals G) : Diagonals G :=
  ⟨d.right,d.left,d.right_two,d.left_two,fun x hx y hy => (d.across y hy x hx).symm⟩

omit [DecidableEq V] in
theorem swap_ne (d : Diagonals G) : d.swap≠d := by
  intro h
  have he := congrArg Diagonals.left h
  change d.right=d.left at he
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [d.left_two]; decide)
  exact (Finset.disjoint_left.mp d.disjoint hx) (he.symm ▸ hx)

def square (d : Diagonals G) : G.Subgraph where
  verts := (d.left : Set V) ∪ (d.right : Set V)
  Adj := fun x y => (x∈d.left ∧ y∈d.right) ∨ (x∈d.right ∧ y∈d.left)
  adj_sub := by
    rintro x y (⟨hx,hy⟩|⟨hx,hy⟩)
    · exact d.across x hx y hy
    · exact (d.across y hy x hx).symm
  edge_vert := by
    rintro x y (⟨hx,_⟩|⟨hx,_⟩)
    · exact Or.inl hx
    · exact Or.inr hx
  symm := ⟨by
    rintro x y (⟨hx,hy⟩|⟨hx,hy⟩)
    · exact Or.inr ⟨hy,hx⟩
    · exact Or.inl ⟨hy,hx⟩⟩

omit [DecidableEq V] in
theorem square_swap (d : Diagonals G) : d.swap.square=d.square := by
  apply SimpleGraph.Subgraph.ext
  · exact Set.union_comm _ _
  · funext x y
    apply propext
    exact or_comm

omit [DecidableEq V] in
private theorem left_nonadj (d : Diagonals G) {x y : V} (hx : x∈d.left) (hy : y∈d.left) :
    ¬ d.square.Adj x y := by
  rintro (⟨_,hr⟩|⟨hr,_⟩)
  · exact (Finset.disjoint_left.mp d.disjoint hy) hr
  · exact (Finset.disjoint_left.mp d.disjoint hx) hr

omit [DecidableEq V] in
private theorem eq_of_anchored {d e : Diagonals G} (h : d.square=e.square)
    {a : V} (hd : a∈d.left) (he : a∈e.left) : d=e := by
  have hv := congrArg SimpleGraph.Subgraph.verts h
  have ha := congrArg SimpleGraph.Subgraph.Adj h
  have hlsub : d.left⊆e.left := by
    intro x hx
    have hu : x∈e.square.verts := hv ▸ (show x∈d.square.verts from Or.inl hx)
    rcases hu with hl|hr
    · exact hl
    · exact ((left_nonadj d hd hx) (by rw [ha]; exact Or.inl ⟨he,hr⟩)).elim
  have hl : d.left=e.left := Finset.eq_of_subset_of_card_le hlsub (by rw [d.left_two,e.left_two])
  have hrsub : d.right⊆e.right := by
    intro x hx
    have hu : x∈e.square.verts := hv ▸ (show x∈d.square.verts from Or.inr hx)
    rcases hu with hLeft|hRight
    · have hL : x∈d.left := hl.symm ▸ hLeft
      exact ((Finset.disjoint_left.mp d.disjoint hL) hx).elim
    · exact hRight
  have hr : d.right=e.right := Finset.eq_of_subset_of_card_le hrsub (by rw [d.right_two,e.right_two])
  exact Diagonals.ext hl hr

omit [DecidableEq V] in
theorem eq_or_swap_of_square_eq {d e : Diagonals G} (h : d.square=e.square) :
    d=e ∨ d=e.swap := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [d.left_two]; decide)
  have he : a∈e.square.verts := h ▸ (show a∈d.square.verts from Or.inl ha)
  rcases he with hl|hr
  · exact Or.inl (eq_of_anchored h ha hl)
  · exact Or.inr (eq_of_anchored (h.trans e.square_swap.symm) ha hr)

private theorem c4_parity (i j : Fin 4) :
    (cycleGraph 4).Adj i j ↔ i.val%2≠j.val%2 := by decide +revert

/-- Two unordered opposite pairs with every cross-edge give a literal
four-cycle subgraph, even when the ambient graph has extra edges. -/
theorem square_iso (d : Diagonals G) : Nonempty (d.square.coe ≃g cycleGraph 4) := by
  obtain ⟨a,c,hac,hL⟩ := Finset.card_eq_two.mp d.left_two
  obtain ⟨b,e,hbe,hR⟩ := Finset.card_eq_two.mp d.right_two
  have hab : a≠b := (d.across a (by simp [hL]) b (by simp [hR])).ne
  have hae : a≠e := (d.across a (by simp [hL]) e (by simp [hR])).ne
  have hcb : c≠b := (d.across c (by simp [hL]) b (by simp [hR])).ne
  have hce : c≠e := (d.across c (by simp [hL]) e (by simp [hR])).ne
  let f : Fin 4→V := ![a,b,c,e]
  let g (i : Fin 4) : d.square.verts := ⟨f i,by
    fin_cases i <;> simp [f,square,hL,hR]⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j h
      have hh := congrArg Subtype.val h
      change f i=f j at hh
      fin_cases i <;> fin_cases j <;> simp [f] at hh ⊢ <;> simp_all
    · intro x
      have hx := x.property
      change x.val∈d.left ∨ x.val∈d.right at hx
      simp only [hL,hR,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with (ha|hc)|(hb|he)
      · exact ⟨0,Subtype.ext ha.symm⟩
      · exact ⟨2,Subtype.ext hc.symm⟩
      · exact ⟨1,Subtype.ext hb.symm⟩
      · exact ⟨3,Subtype.ext he.symm⟩
  let iso : (cycleGraph 4) ≃g d.square.coe := ⟨Equiv.ofBijective g hg,by
    intro i j
    change d.square.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j
    rw [c4_parity]
    fin_cases i <;> fin_cases j <;>
      simp [square,f,hL,hR,hac,hbe,hab,hae,hcb,hce,hac.symm,hbe.symm,
        hab.symm,hae.symm,hcb.symm,hce.symm]⟩
  exact ⟨iso.symm⟩


/-- Every cycle has the opposite vertex pairs obtained by transporting the
two parity classes of the standard labelled four-cycle. -/
theorem square_surjects (H : G.Subgraph) (hH : Nonempty (H.coe ≃g cycleGraph 4)) :
    ∃ d : Diagonals G, d.square=H := by
  obtain ⟨iso⟩ := hH
  let g := iso.symm
  let f (i : Fin 4) : V := (g i).val
  have inj : Function.Injective f := Subtype.val_injective.comp g.injective
  have map_adj (i j : Fin 4) : H.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j :=
    g.map_rel_iff'
  let d : Diagonals G :=
    ⟨{f 0,f 2},{f 1,f 3},
      Finset.card_eq_two.mpr ⟨f 0,f 2,fun e => (by decide : (0:Fin 4)≠2) (inj e),rfl⟩,
      Finset.card_eq_two.mpr ⟨f 1,f 3,fun e => (by decide : (1:Fin 4)≠3) (inj e),rfl⟩,
      by
        intro x hx y hy
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
          exact H.adj_sub ((map_adj _ _).mpr (by decide))⟩
  have allVert (i : Fin 4) : f i∈H.verts := (g i).property
  have vertexSet : d.square.verts=H.verts := by
    ext x
    constructor
    · intro hx
      simp only [square,Set.mem_union,Finset.mem_coe,d,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with (rfl|rfl)|(rfl|rfl)
      all_goals exact allVert _
    · intro hx
      obtain ⟨i,hi⟩ := g.surjective ⟨x,hx⟩
      have he : f i=x := congrArg Subtype.val hi
      rw [←he]
      fin_cases i <;> simp [square,d]
  have hlabel (i j : Fin 4) : d.square.Adj (f i) (f j) ↔ H.Adj (f i) (f j) := by
    rw [map_adj,c4_parity]
    simp only [square,d,Finset.mem_insert,Finset.mem_singleton,inj.eq_iff]
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨d,SimpleGraph.Subgraph.ext vertexSet ?_⟩
  funext x y
  apply propext
  have help (hx : x∈H.verts) (hy : y∈H.verts) : d.square.Adj x y ↔ H.Adj x y := by
    obtain ⟨i,hi⟩ := g.surjective ⟨x,hx⟩
    obtain ⟨j,hj⟩ := g.surjective ⟨y,hy⟩
    have e₁ : f i=x := congrArg Subtype.val hi
    have e₂ : f j=y := congrArg Subtype.val hj
    rw [←e₁,←e₂,hlabel]
  constructor
  · intro h
    have hx : x∈H.verts := vertexSet ▸ d.square.edge_vert h
    have hy : y∈H.verts := vertexSet ▸ d.square.edge_vert (d.square.adj_symm h)
    exact (help hx hy).mp h
  · intro h
    exact (help (H.edge_vert h) (H.edge_vert (H.adj_symm h))).mpr h

end Diagonals

/-- Literal subgraphs of `G` isomorphic to the four-cycle, counted by edge sets
and vertex sets rather than by a choice of labelled embedding. -/
noncomputable def literalCount (G : SimpleGraph V) : ℕ :=
  {H : G.Subgraph | Nonempty (H.coe ≃g cycleGraph 4)}.ncard

private def pairs [Fintype V] : Finset (Finset V) :=
  (Finset.univ : Finset V).powersetCard 2

/-- The common neighbors of a set of vertices. -/
noncomputable def common [Fintype V] (G : SimpleGraph V) (A : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∀ u ∈ A, G.Adj u v

private theorem mem_common [Fintype V] {G : SimpleGraph V} {A : Finset V} {v : V} :
    v ∈ common G A ↔ ∀ u ∈ A, G.Adj u v := by
  classical
  simp [common]

private theorem diagonal_card [Fintype V] (G : SimpleGraph V) :
    Nat.card (Diagonals G) = 2 * literalCount G := by
  classical
  let S : Set G.Subgraph := {H | Nonempty (H.coe ≃g cycleGraph 4)}
  let f : Diagonals G → S := fun d => ⟨d.square,d.square_iso⟩
  let : Fintype S := Fintype.ofFinite S
  let : Finite (Diagonals G) :=
    Finite.of_injective (fun d : Diagonals G => (d.left,d.right))
      (fun _ _ h => Diagonals.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have fiber (H : S) : Nat.card {d // f d = H} = 2 := by
    obtain ⟨d,hd⟩ := Diagonals.square_surjects H.val H.property
    have equality : {e | f e = H} = ({d,d.swap} : Set (Diagonals G)) := by
      ext e
      change f e = H ↔ e = d ∨ e = d.swap
      constructor
      · intro he
        exact Diagonals.eq_or_swap_of_square_eq
          ((congrArg (fun x : S => x.val) he).trans hd.symm)
      · rintro (rfl|rfl)
        · exact Subtype.ext hd
        · exact Subtype.ext (d.square_swap.trans hd)
    change Nat.card ↑{d | f d = H} = 2
    rw [Nat.card_coe_set_eq,equality,Set.ncard_pair (Ne.symm d.swap_ne)]
  calc
    Nat.card (Diagonals G) = Nat.card (Σ H : S, {d // f d = H}) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = ∑ H : S, Nat.card {d // f d = H} := Nat.card_sigma
    _ = 2 * literalCount G := by
      simp only [fiber,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Nat.mul_comm]
      rfl

private noncomputable def diagonalEquiv [Fintype V] (G : SimpleGraph V) :
    Diagonals G ≃ Σ A : ↑(pairs (V:=V)), ↑((common G A).powersetCard 2) where
  toFun d :=
    ⟨⟨d.left,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,d.left_two⟩⟩,
      ⟨d.right,Finset.mem_powersetCard.mpr
        ⟨fun _ hy => mem_common.mpr (fun x hx => d.across x hx _ hy),d.right_two⟩⟩⟩
  invFun x :=
    ⟨x.1,x.2,(Finset.mem_powersetCard.mp x.1.property).2,
      (Finset.mem_powersetCard.mp x.2.property).2,
      fun a ha b hb => mem_common.mp ((Finset.mem_powersetCard.mp x.2.property).1 hb) a ha⟩
  left_inv d := Diagonals.ext rfl rfl
  right_inv := by
    rintro ⟨⟨A,hA⟩,⟨B,hB⟩⟩
    rfl

/-- Every four-cycle is counted twice by choosing an unordered pair of vertices
and then an unordered pair of their common neighbors. -/
theorem twice_literalCount [Fintype V] (G : SimpleGraph V) :
    2 * literalCount G =
      ∑ A ∈ (Finset.univ : Finset V).powersetCard 2, ((common G A).card).choose 2 := by
  classical
  change _ = ∑ A ∈ pairs, ((common G A).card).choose 2
  rw [←diagonal_card,Nat.card_congr (diagonalEquiv G),Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powersetCard]
  exact Finset.sum_attach (pairs (V:=V)) (fun A => ((common G A).card).choose 2)

/-- Counting pairs of neighbors around each possible middle vertex gives
the same number of two-edge paths as counting common neighbors of endpoint pairs. -/
theorem sum_common_card [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ A ∈ (Finset.univ : Finset V).powersetCard 2, (common G A).card) =
      ∑ v : V, (G.degree v).choose 2 := by
  classical
  have middle (v : V) :
      (pairs (V:=V)).filter (fun A => ∀ u ∈ A, G.Adj u v) =
        (G.neighborFinset v).powersetCard 2 := by
    ext A
    simp only [Finset.mem_filter, pairs, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨_,hcard⟩,h⟩ =>
      ⟨fun u hu => (G.mem_neighborFinset v u).mpr (h u hu).symm,hcard⟩,
      fun ⟨h,hcard⟩ => ⟨⟨Finset.subset_univ _,hcard⟩,
        fun u hu => ((G.mem_neighborFinset v u).mp (h hu)).symm⟩⟩
  change (∑ A ∈ pairs, (common G A).card) = _
  calc
    _ = ∑ A ∈ pairs, ∑ v : V, if ∀ u ∈ A, G.Adj u v then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      have hA : common G A = Finset.univ.filter (fun v => ∀ u ∈ A, G.Adj u v) := by
        ext v
        simp [mem_common]
      rw [hA,Finset.card_filter]
    _ = ∑ v : V, ∑ A ∈ pairs, if ∀ u ∈ A, G.Adj u v then 1 else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [←Finset.card_filter,middle,Finset.card_powersetCard,
        G.card_neighborFinset_eq_degree]

/-- Every pair with at least one common neighbor accounts for one path.
Every excess path can be assigned to a pair of common neighbors. -/
theorem wedge_surplus_le_twice_literalCount [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ v : V, (G.degree v).choose 2) ≤ (Fintype.card V).choose 2 + 2 * literalCount G := by
  classical
  rw [←sum_common_card,twice_literalCount]
  have h (m : ℕ) : m ≤ 1 + m.choose 2 := by
    cases m with
    | zero => omega
    | succ m =>
      rw [show 2=1+1 by decide,Nat.choose_succ_succ,Nat.choose_one_right]
      omega
  calc
    _ ≤ ∑ A ∈ (Finset.univ : Finset V).powersetCard 2,
          (1 + ((common G A).card).choose 2) := Finset.sum_le_sum fun _ _ => h _
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp

/-- A wedge surplus greater than two certifies at least two distinct
literal four-cycles. -/
theorem two_copies_of_wedge_surplus [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (h : (Fintype.card V).choose 2 + 2 < ∑ v : V, (G.degree v).choose 2) :
    2 ≤ literalCount G := by
  have := wedge_surplus_le_twice_literalCount G
  omega

/-- Counting length-two paths and applying Cauchy-Schwarz to the degree
sequence gives an edge-only lower bound for the number of literal cycles. -/
theorem edge_square_bound [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (2 * G.edgeFinset.card)^2 ≤ Fintype.card V *
      (2 * G.edgeFinset.card + 2 * (Fintype.card V).choose 2 + 4 * literalCount G) := by
  classical
  have sq (d : ℕ) : d^2 = d + 2 * d.choose 2 := by
    rw [Nat.choose_two_right,Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self _))]
    rw [Nat.mul_sub,pow_two,Nat.mul_one]
    have h : d ≤ d*d := Nat.le_mul_self d
    omega
  have sqsum :
      (∑ v : V, (G.degree v)^2) =
        2 * G.edgeFinset.card + 2 * ∑ v : V, (G.degree v).choose 2 := by
    simp only [sq,Finset.sum_add_distrib,←Finset.mul_sum,G.sum_degrees_eq_twice_card_edges]
  have cs := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun v : V => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges,Finset.card_univ,sqsum] at cs
  have wedges := wedge_surplus_le_twice_literalCount G
  refine cs.trans (Nat.mul_le_mul_left _ ?_)
  omega

/-- An arithmetic edge threshold implies the exact lower bound in the
Erdős--Simonovits two-copy question. -/
theorem two_copies_of_edge_threshold [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Fintype.card V * (2*G.edgeFinset.card + 2*(Fintype.card V).choose 2 + 4) <
      (2*G.edgeFinset.card)^2) :
    2 ≤ {H : G.Subgraph | Nonempty (H.coe ≃g cycleGraph 4)}.ncard := by
  change 2 ≤ literalCount G
  by_contra! hsmall
  have hle := Nat.mul_le_mul_left (Fintype.card V)
    (show 2*G.edgeFinset.card + 2*(Fintype.card V).choose 2 + 4*literalCount G ≤
      2*G.edgeFinset.card + 2*(Fintype.card V).choose 2 + 4 by omega)
  exact (not_le_of_gt h) ((edge_square_bound G).trans hle)

end OMA.FourCycleDiagonals

#print axioms OMA.FourCycleDiagonals.Diagonals.square_iso
#print axioms OMA.FourCycleDiagonals.Diagonals.eq_or_swap_of_square_eq
#print axioms OMA.FourCycleDiagonals.Diagonals.square_surjects
#print axioms OMA.FourCycleDiagonals.twice_literalCount
#print axioms OMA.FourCycleDiagonals.sum_common_card
#print axioms OMA.FourCycleDiagonals.wedge_surplus_le_twice_literalCount
#print axioms OMA.FourCycleDiagonals.two_copies_of_wedge_surplus
#print axioms OMA.FourCycleDiagonals.edge_square_bound
#print axioms OMA.FourCycleDiagonals.two_copies_of_edge_threshold
