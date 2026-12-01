import QuarticGraph
namespace QuarticCover
open SimpleGraph QuarticGraph

structure Voltage (A : Type) where
  move : Fin 21 → Fin 21 → Equiv.Perm A
  back : ∀ u v i, move v u (move u v i) = i

def lift {A : Type} (L : Voltage A) : SimpleGraph (Fin 21 × A) where
  Adj p q := brinkmann.Adj p.1 q.1 ∧ L.move p.1 q.1 p.2 = q.2
  symm := ⟨fun p q h => ⟨h.1.symm, by rw [← h.2, L.back]⟩⟩
  loopless := ⟨fun p h => h.1.ne rfl⟩

private def stable (v : Fin 21) := (116812 : Nat).testBit v.val
private def depthOdd (v : Fin 21) := (401840 : Nat).testBit v.val
private def arc (u v : Fin 21) : Prop :=
    (u = 0 ∧ v = 5) ∨
    (u = 0 ∧ v = 7) ∨
    (u = 0 ∧ v = 13) ∨
    (u = 5 ∧ v = 12) ∨
    (u = 7 ∧ v = 1) ∨
    (u = 7 ∧ v = 20) ∨
    (u = 13 ∧ v = 19) ∨
    (u = 12 ∧ v = 18) ∨
    (u = 1 ∧ v = 8) ∨
    (u = 20 ∧ v = 17) ∨
    (u = 18 ∧ v = 10) ∨
    (u = 17 ∧ v = 9) ∨
    (u = 10 ∧ v = 4)

private instance : DecidableRel arc := fun u v => by unfold arc; infer_instance

private theorem edge_types : ∀ u v : Fin 21, brinkmann.Adj u v →
    (stable u = true ∧ stable v = false) ∨ (stable u = false ∧ stable v = true) ∨
    ((arc u v ∨ arc v u) ∧ stable u = false ∧ stable v = false ∧ depthOdd u ≠ depthOdd v) ∨
    (u=12 ∧ v=20) ∨ (u=20 ∧ v=12) := by decide

private def coords {A : Type} (L : Voltage A) (v : Fin 21) : Equiv.Perm A :=
  let t0 := Equiv.refl A
  let t5 := t0.trans (L.move 0 5)
  let t7 := t0.trans (L.move 0 7)
  let t13 := t0.trans (L.move 0 13)
  let t12 := t5.trans (L.move 5 12)
  let t1 := t7.trans (L.move 7 1)
  let t20 := t7.trans (L.move 7 20)
  let t19 := t13.trans (L.move 13 19)
  let t18 := t12.trans (L.move 12 18)
  let t8 := t1.trans (L.move 1 8)
  let t17 := t20.trans (L.move 20 17)
  let t10 := t18.trans (L.move 18 10)
  let t9 := t17.trans (L.move 17 9)
  let t4 := t10.trans (L.move 10 4)
  (![t0,t1,t0,t0,t4,t5,t0,t7,t8,t9,t10,t0,t12,t13,t0,t0,t0,t17,t18,t19,t20] : Fin 21 → Equiv.Perm A) v

private theorem follow {A : Type} (L : Voltage A) {u v : Fin 21} (h : arc u v) (i : A) :
    L.move u v (coords L u i) = coords L v i := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

private def closing {A : Type} (L : Voltage A) : Equiv.Perm A :=
  (coords L 12).trans ((L.move 12 20).trans (coords L 20).symm)

private theorem constant_pentagon {A : Type} (L : Voltage A) (i : A) (fixed : closing L i = i) :
    (lift L).egirth ≤ 5 := by
  let s (v : Fin 21) : Fin 21 × A := (v,coords L v i)
  have fwd {u v : Fin 21} (a : brinkmann.Adj u v) (e : arc u v) : (lift L).Adj (s u) (s v) :=
    ⟨a,follow L e i⟩
  have e0 : (lift L).Adj (s 0) (s 5) := fwd (by decide) (by decide)
  have e1 : (lift L).Adj (s 5) (s 12) := fwd (by decide) (by decide)
  have e2 : (lift L).Adj (s 12) (s 20) := by
    refine ⟨show brinkmann.Adj 12 20 by decide, ?_⟩
    exact (coords L 20).symm_apply_eq.mp fixed
  have e3 : (lift L).Adj (s 20) (s 7) := (fwd (u:=7) (v:=20) (by decide) (by decide)).symm
  have e4 : (lift L).Adj (s 7) (s 0) := (fwd (u:=0) (v:=7) (by decide) (by decide)).symm
  let w := Walk.cons e0 (.cons e1 (.cons e2 (.cons e3 (.cons e4 .nil))))
  have cyc : w.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    constructor
    · simp [w,Walk.isPath_def,s,Prod.mk.injEq]
    · change 3 ≤ 5; decide
  simpa [w] using egirth_le_length (w:=w) cyc

private theorem alternate4 (p : Equiv.Perm (Fin 4)) (h : ∀ i, p i ≠ i) :
    ∃ f : Fin 4 → Bool, ∀ i, f (p i) = !(f i) := by
  have all : ∀ k : Fin 4 → Fin 4, Function.Injective k → (∀ i, k i ≠ i) →
      ∃ f : Fin 4 → Bool, ∀ i, f (k i) = !(f i) := by decide +kernel
  exact all p p.injective h

private def bitColor (a b : Bool) : Fin 3 := if a=b then 0 else 1

theorem color_of_alternation {A : Type} (L : Voltage A) (f : A → Bool)
    (alt : ∀ i, f (closing L i) = !(f i)) : (lift L).Colorable 3 := by
  let value (u : Fin 21) (i : A) : Fin 3 :=
    if stable u then 2 else bitColor (f ((coords L u).symm i)) (depthOdd u)
  have low (a b : Bool) : bitColor a b ≠ 2 := by cases a <;> cases b <;> decide
  have flip1 (a b c : Bool) : b≠c → bitColor a b ≠ bitColor a c := by decide +revert
  have flip2 (a : Bool) : bitColor a false ≠ bitColor (!a) false := by cases a <;> decide
  have tree {u v : Fin 21} {i j : A} (a : arc u v) (e : L.move u v i=j) :
      (coords L u).symm i = (coords L v).symm j := by
    apply (coords L v).injective
    rw [Equiv.apply_symm_apply, ←follow L a, Equiv.apply_symm_apply,e]
  have close {i j : A} (e : L.move 12 20 i=j) : value 12 i ≠ value 20 j := by
    have hh := alt ((coords L 12).symm i)
    have h : closing L ((coords L 12).symm i) = (coords L 20).symm j := by simp [closing,e]
    rw [h] at hh
    change bitColor _ false ≠ bitColor _ false
    rw [hh]
    exact flip2 _
  refine ⟨Coloring.mk (fun v => value v.1 v.2) ?_⟩
  rintro ⟨u,i⟩ ⟨v,j⟩ ⟨a,e⟩
  change L.move u v i = j at e
  rcases edge_types u v a with ⟨s,t⟩|⟨s,t⟩|⟨ar,s,t,p⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa [value,s,t] using (low (f ((coords L v).symm j)) (depthOdd v)).symm
  · simpa [value,s,t] using low (f ((coords L u).symm i)) (depthOdd u)
  · have eq : (coords L u).symm i = (coords L v).symm j := by
      rcases ar with h|h
      · exact tree h e
      · exact (tree h (by rw [← e,L.back])).symm
    simpa [value,s,t,eq] using flip1 (f ((coords L v).symm j)) _ _ p
  · exact close e
  · exact (close (by rw [← e,L.back])).symm

theorem four_sheeted (L : Voltage (Fin 4)) (large : 6 ≤ (lift L).egirth) : (lift L).Colorable 3 := by
  have h (i : Fin 4) : closing L i ≠ i := by
    intro hi
    have bad : (6 : ℕ∞) ≤ 5 := large.trans (constant_pentagon L i hi)
    norm_num at bad
  obtain ⟨f,alt⟩ := alternate4 _ h
  exact color_of_alternation L f alt
#print axioms color_of_alternation
#print axioms four_sheeted
end QuarticCover

namespace QuarticCover
/-- Monodromy of the specified base pentagon in spanning-tree coordinates. -/
def pentagonMonodromy {A : Type} (L : Voltage A) : Equiv.Perm A := closing L

theorem pentagon_no_fixed {A : Type} (L : Voltage A) (large : 6 ≤ (lift L).egirth) (i : A) :
    pentagonMonodromy L i ≠ i := by
  intro h
  have bad : (6 : ℕ∞) ≤ 5 := large.trans (constant_pentagon L i h)
  norm_num at bad
end QuarticCover

