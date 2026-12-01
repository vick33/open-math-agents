import Mathlib

/-! FIFO midpoint characterization of a word interleaved with itself. The generic Merge and Run lemmas are reused from the A384728 queue proof. -/
namespace OMA.ShuffleMidpoint
inductive Merge {α : Type*} : List α → List α → List α → Prop
  | nil : Merge [] [] []
  | left (a : α) {x y w} : Merge x y w → Merge (a::x) y (a::w)
  | right (a : α) {x y w} : Merge x y w → Merge x (a::y) (a::w)

theorem Merge.swap {α : Type*} {x y w : List α} (h : Merge x y w) : Merge y x w := by
  induction h with
  | nil => exact .nil
  | left a _ ih => exact .right a ih
  | right a _ ih => exact .left a ih

inductive Run {α : Type*} : List α → List α → List α → List α → Prop
  | stop (q) : Run [] q [] q
  | emit (a : α) {w q x r} : Run w (q++[a]) x r → Run (a::w) q (a::x) r
  | pop (a : α) {w q x r} : Run w q x r → Run (a::w) (a::q) x r

theorem merge_run {α : Type*} (w : List α) :
    ∀ x q, Merge x (q++x) w → Run w q x [] := by
  induction w with
  | nil =>
    intro x q h
    generalize hy : q++x=y at h
    cases h
    simp at hy
    exact hy ▸ Run.stop []
  | cons a w ih =>
    intro x q h
    generalize hy : q++x=y at h
    cases h with
    | left _ h' =>
      apply Run.emit
      apply ih
      simpa [←hy,List.append_assoc] using h'
    | right _ h' =>
      cases q with
      | nil =>
        simp only [List.nil_append] at hy
        subst x
        apply Run.emit
        apply ih
        simpa using h'.swap
      | cons b q =>
        simp only [List.cons_append,List.cons.injEq] at hy
        obtain ⟨rfl,rfl⟩ := hy
        exact Run.pop _ (ih _ _ h')

theorem Run.split {α : Type*} (w₁ w₂ : List α) {q x r : List α}
    (h : Run (w₁++w₂) q x r) :
    ∃ x₁ x₂ q', x=x₁++x₂ ∧ Run w₁ q x₁ q' ∧ Run w₂ q' x₂ r := by
  induction w₁ generalizing q x with
  | nil => exact ⟨[],x,q,rfl,.stop _,h⟩
  | cons a w₁ ih =>
    cases h with
    | emit _ hs =>
      obtain ⟨x₁,x₂,q',rfl,h₁,h₂⟩ := ih hs
      exact ⟨a::x₁,x₂,q',rfl,.emit _ h₁,h₂⟩
    | pop _ hs =>
      obtain ⟨x₁,x₂,q',rfl,h₁,h₂⟩ := ih hs
      exact ⟨x₁,x₂,q',rfl,.pop _ h₁,h₂⟩

theorem Run.block {α : Type*} {w q x r : List α} (h : Run w q x r) :
    ∃ y, Merge x y w ∧ q++x=y++r := by
  induction h with
  | stop q => exact ⟨[],.nil,by simp⟩
  | emit a _ ih =>
    obtain ⟨y,hy,eq⟩ := ih
    exact ⟨y,.left _ hy,by simpa [List.append_assoc] using eq⟩
  | pop a _ ih =>
    obtain ⟨y,hy,eq⟩ := ih
    exact ⟨a::y,.right _ hy,by simp [eq]⟩

def Trace {α : Type*} (w a b : List α) : Prop := ∃ x, Run w a x b

theorem Trace.append {α : Type*} {a b c u v : List α} (hu : Trace u a b) (hv : Trace v b c) :
    Trace (u++v) a c := by
  obtain ⟨x,hx⟩ := hu
  induction hx with
  | stop _ => simpa using hv
  | emit a _ ih =>
    obtain ⟨z,hz⟩ := ih hv
    exact ⟨a::z,Run.emit a hz⟩
  | pop a _ ih =>
    obtain ⟨z,hz⟩ := ih hv
    exact ⟨z,Run.pop a hz⟩

theorem Trace.reverse {α : Type*} {w a b : List α} (h : Trace w a b) :
    Trace w.reverse b.reverse a.reverse := by
  obtain ⟨x,hx⟩ := h
  induction hx with
  | stop q => exact ⟨[],Run.stop q.reverse⟩
  | @emit v w q x r _ ih =>
    have hp : Trace [v] (v::q.reverse) q.reverse := ⟨[],Run.pop v (Run.stop _)⟩
    exact (by simpa using (Trace.append (by simpa using ih : Trace w.reverse r.reverse (v::q.reverse)) hp))
  | @pop v w q x r _ ih =>
    have he : Trace [v] q.reverse (q.reverse++[v]) := ⟨[v],Run.emit v (Run.stop _)⟩
    simpa using Trace.append ih he

/-- Distinct full words can be counted by a union over compatible midpoint queues. -/
theorem square_iff_midpoint {α : Type*} (u v : List α) :
    (∃ x, Merge x x (u++v.reverse)) ↔ ∃ q, Trace u [] q ∧ Trace v [] q.reverse := by
  constructor
  · rintro ⟨x,hx⟩
    have hr := merge_run (u++v.reverse) x [] (by simpa using hx)
    obtain ⟨x₁,x₂,q,_,h₁,h₂⟩ := Run.split u v.reverse hr
    refine ⟨q,⟨x₁,h₁⟩,?_⟩
    simpa using (Trace.reverse (show Trace v.reverse q [] from ⟨x₂,h₂⟩))
  · rintro ⟨q,hu,hv⟩
    have hb : Trace v.reverse q [] := by simpa using hv.reverse
    obtain ⟨x,hx⟩ := hu.append hb
    obtain ⟨y,hy,hxy⟩ := hx.block
    have eq : x=y := by simpa using hxy
    exact ⟨x,eq ▸ hy⟩
end OMA.ShuffleMidpoint
#print axioms OMA.ShuffleMidpoint.square_iff_midpoint

