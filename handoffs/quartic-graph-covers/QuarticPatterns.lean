import QuarticAffine
namespace QuarticAffine
open SimpleGraph

structure Edge where
  u : ℕ
  v : ℕ
  gain : ℕ
deriving Inhabited

abbrev Pattern := Array (Option (ℕ × Bool))

def equation (p : Pattern) (e : Edge) : ℕ :=
  match p[e.u]!,p[e.v]! with
  | none,none => 1
  | some (a,b),some (c,d) => if b=d then (a ^^^ c ^^^ (if b then e.gain else 0) ^^^ 1) else 1
  | _,_ => 0

def colorValue (x : ℕ → Bool) (n : ℕ) (p : Pattern) (u : ℕ) (i : Bool) : Fin 3 :=
  match p[u]! with
  | none => 2
  | some (r,flip) => if eval x n r ^^ (i && flip) then 1 else 0

private theorem color_edge (x : ℕ → Bool) (n : ℕ) (e : Edge) (p : Pattern)
    (sat : eval x n (equation p e) = false) (i j : Bool) (sheets : (i ^^ j) = eval x n e.gain) :
    colorValue x n p e.u i ≠ colorValue x n p e.v j := by
  cases h : p[e.u]! with
  | none =>
    cases t : p[e.v]! with
    | none => simp [equation,h,t] at sat
    | some a =>
      obtain ⟨r,flip⟩ := a
      simp only [colorValue,h,t]
      split <;> decide
  | some a =>
    obtain ⟨r,flip⟩ := a
    cases t : p[e.v]! with
    | none =>
      simp only [colorValue,h,t]
      split <;> decide
    | some b =>
      obtain ⟨q,other⟩ := b
      by_cases same : flip=other
      · subst other
        simp only [equation,h,t,if_true,eval_xor,eval_one] at sat
        simp only [colorValue,h,t]
        cases flip <;> cases a : eval x n r <;> cases b : eval x n q <;>
          cases i <;> cases j <;> simp_all
      · simp [equation,h,t,same] at sat

def doubleGraph (V d : ℕ) (x : ℕ → Bool) (edges : List Edge) : SimpleGraph (Fin V × Bool) where
  Adj u v := u.1 ≠ v.1 ∧ ∃ e ∈ edges,
    ((u.1.val=e.u ∧ v.1.val=e.v) ∨ (u.1.val=e.v ∧ v.1.val=e.u)) ∧ (u.2 ^^ v.2) = eval x d e.gain
  symm := ⟨by
    rintro u v ⟨ne,e,he,(⟨a,b⟩|⟨a,b⟩),g⟩
    · exact ⟨ne.symm,e,he,.inr ⟨b,a⟩,(Bool.xor_comm _ _).trans g⟩
    · exact ⟨ne.symm,e,he,.inl ⟨b,a⟩,(Bool.xor_comm _ _).trans g⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def goalsFor (edges : List Edge) (patterns : List Pattern) : List (List ℕ) :=
  (patterns.map fun p => edges.map (equation p)) ++ [edges.map Edge.gain]

theorem coloring_of_check (V d : ℕ) (x : ℕ → Bool) (edges : List Edge) (patterns : List Pattern)
    (cert : ProofTree) (ok : cert.check (goalsFor edges patterns) [] = true)
    (nonzero : ∃ e ∈ edges, eval x d e.gain = true) : (doubleGraph V d x edges).Colorable 3 := by
  obtain ⟨rows,hr,sat⟩ := cert.sound _ [] x d ok (by simp [holds])
  rcases List.mem_append.mp hr with good|er
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp good
    refine ⟨Coloring.mk (fun v => colorValue x d p v.1.val v.2) ?_⟩
    rintro u v ⟨_,e,he,ends,voltage⟩
    have H := sat _ (List.mem_map.mpr ⟨e,he,rfl⟩)
    rcases ends with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
      exact color_edge x d e p H _ _ voltage
    · rw [a,b]
      exact (color_edge x d e p H _ _ ((Bool.xor_comm _ _).trans voltage)).symm
  · have eq : rows=edges.map Edge.gain := by simpa using er
    subst rows
    obtain ⟨e,he,h⟩ := nonzero
    have bad := sat _ (List.mem_map.mpr ⟨e,he,rfl⟩)
    simp_all

theorem nonzero_of_connected (V d : ℕ) (hV : 0 < V) (x : ℕ → Bool) (edges : List Edge)
    (connected : (doubleGraph V d x edges).Connected) : ∃ e ∈ edges, eval x d e.gain = true := by
  classical
  by_contra! h
  have invariant {u v : Fin V × Bool} (walk : (doubleGraph V d x edges).Walk u v) : u.2=v.2 := by
    induction walk with
    | nil => rfl
    | cons adj tail ih =>
      obtain ⟨_,e,he,_,sym⟩ := adj
      have z := h e he
      simp_all
  let a : Fin V := ⟨0,hV⟩
  obtain ⟨w⟩ := connected.preconnected (a,false) (a,true)
  exact Bool.noConfusion (invariant w)
#print axioms coloring_of_check

def gauges (p : Array ℕ) (e : Edge) : ℕ := p[e.u]! ^^^ p[e.v]! ^^^ e.gain

def rawGoals (edges : List Edge) (patterns : List Pattern) (poles : Array ℕ) : List (List ℕ) :=
  (patterns.map fun p => edges.map (equation p)) ++ [edges.map (gauges poles)]

theorem coloring_or_layers (V d : ℕ) (x : ℕ → Bool) (edges : List Edge) (patterns : List Pattern)
    (poles : Array ℕ) (cert : ProofTree) (ok : cert.check (rawGoals edges patterns poles) [] = true) :
    (doubleGraph V d x edges).Colorable 3 ∨ holds x d (edges.map (gauges poles)) := by
  obtain ⟨rows,hr,sat⟩ := cert.sound _ [] x d ok (by simp [holds])
  rcases List.mem_append.mp hr with good|er
  · left
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp good
    refine ⟨Coloring.mk (fun v => colorValue x d p v.1.val v.2) ?_⟩
    rintro u v ⟨_,e,he,ends,voltage⟩
    have H := sat _ (List.mem_map.mpr ⟨e,he,rfl⟩)
    rcases ends with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
      exact color_edge x d e p H _ _ voltage
    · rw [a,b]
      exact (color_edge x d e p H _ _ ((Bool.xor_comm _ _).trans voltage)).symm
  · have eq : rows=edges.map (gauges poles) := by simpa using er
    exact .inr (eq ▸ sat)

theorem connected_raw (V d : ℕ) (hV : 0 < V) (x : ℕ → Bool) (edges : List Edge)
    (patterns : List Pattern) (poles : Array ℕ) (cert : ProofTree)
    (ok : cert.check (rawGoals edges patterns poles) [] = true) (hc : (doubleGraph V d x edges).Connected) :
    (doubleGraph V d x edges).Colorable 3 := by
  rcases coloring_or_layers V d x edges patterns poles cert ok with h|h
  · exact h
  let side (u : Fin V × Bool) := u.2 ^^ eval x d poles[u.1.val]!
  have adj_side {u v : Fin V × Bool} (a : (doubleGraph V d x edges).Adj u v) : side u = side v := by
    obtain ⟨_,e,mem,ends,gain⟩ := a
    have hz := h _ (List.mem_map.mpr ⟨e,mem,rfl⟩)
    simp only [gauges,eval_xor] at hz
    rw [←gain] at hz
    have truth : ∀ a b i j : Bool, ((a ^^ b) ^^ (i ^^ j)) = false →
        ((i ^^ a) = (j ^^ b) ∧ (i ^^ b) = (j ^^ a)) := by decide
    have equality := truth _ _ _ _ hz
    unfold side
    rcases ends with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact equality.1
    · exact equality.2
  have invariant {u v : Fin V × Bool} (w : (doubleGraph V d x edges).Walk u v) : side u=side v := by
    induction w with
    | nil => rfl
    | cons adj tail ih => exact (adj_side adj).trans ih
  let a : Fin V := ⟨0,hV⟩
  obtain ⟨w⟩ := hc.preconnected (a,false) (a,true)
  have impossible := invariant w
  simp [side] at impossible
#print axioms connected_raw

end QuarticAffine

