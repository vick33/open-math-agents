import QuarticGraph
namespace QuarticGraph
open SimpleGraph
open scoped Classical

theorem extract_gadget {V : Type} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (reg : F.IsRegularOfDegree 4) (four : F.chromaticNumber=4) (g : ℕ) (large : (g : ℕ∞) ≤ F.egirth) :
    ∃ (D : SimpleGraph V) (x y : V), x ≠ y ∧ D.Colorable 3 ∧ (∀ c : D.Coloring (Fin 3), c x = c y) ∧
      (∀ v, Nat.card ((D ⊔ edge x y).neighborSet v) ≤ 4) ∧ (g : ℕ∞) ≤ (D ⊔ edge x y).egirth := by
  classical
  have hn : ¬ F.Colorable 3 := by
    intro h
    have := h.chromaticNumber_le
    rw [four] at this
    norm_num at this
  obtain ⟨K,sub,minimal⟩ := exists_minimal_le_of_wellFoundedLT (fun J : SimpleGraph V => ¬ J.Colorable 3) F hn
  have kn : K ≠ ⊥ := by
    rintro rfl
    apply minimal.prop
    exact ⟨Coloring.mk (fun _ => (0 : Fin 3)) (fun {_ _} h => False.elim h)⟩
  obtain ⟨x,y,hxy⟩ := ne_bot_iff_exists_adj.mp kn
  let D := K \ edge x y
  have edgeIn : edge x y ≤ K := (edge_le_iff K).mpr (Or.inr hxy)
  have joined : D ⊔ edge x y = K := sdiff_sup_cancel edgeIn
  have neq : ¬ D.Adj x y := by
    intro h
    exact h.2 ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,hxy.ne⟩)
  have lt : D < K := joined ▸ lt_sup_edge D x y hxy.ne neq
  have yes : D.Colorable 3 := by simpa using minimal.not_prop_of_lt lt
  refine ⟨D,x,y,hxy.ne,yes,?_,?_,?_⟩
  · intro c
    by_contra diff
    apply minimal.prop
    rw [← joined]
    refine ⟨Coloring.mk c ?_⟩
    intro u v huv
    change D.Adj u v ∨ (edge x y).Adj u v at huv
    rcases huv with h|h
    · exact c.valid h
    · rcases (edge_adj _ _ _ _).mp h with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
      · exact diff
      · exact fun equal => diff equal.symm
  · intro v
    rw [joined, Nat.card_eq_fintype_card, K.card_neighborSet_eq_degree]
    exact (degree_le_of_le sub).trans (reg v).le
  · rw [joined]
    exact large.trans (egirth_anti sub)

theorem gadgets_necessary (main : ∀ g : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V)
    (_ : DecidableRel G.Adj), G.IsRegularOfDegree 4 ∧ G.chromaticNumber=4 ∧ (g : ℕ∞) ≤ G.egirth) : H1 := by
  intro g _
  obtain ⟨V,inst,G,dec,reg,chr,large⟩ := main g
  letI := inst
  letI := dec
  obtain ⟨D,x,y,h⟩ := extract_gadget G reg chr g large
  exact ⟨V,inst,D,x,y,h⟩

#print axioms extract_gadget
#print axioms gadgets_necessary
end QuarticGraph

