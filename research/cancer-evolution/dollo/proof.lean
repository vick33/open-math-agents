import Statements.«persistent-phylogeny-1-dollo-complexity»

/- A polynomial-time algorithm for 1-Dollo perfect phylogeny.
   @ururk with Codex (gpt-6), building on PR 69 by @mt211211.
   Logical correctness uses the clade closure argument of desk 3257.
   The machine simulation charges individual TM2 steps. -/

-- Closure
/-
  Structural part of the 1-Dollo recognition argument (desk #3257).
  Predicates are sets of leaves. The empty set is included as the null loss.
  This file uses Lean core only.
-/

namespace DolloClosure

abbrev Cluster (α : Type) := α → Prop
abbrev Family (α : Type) := Cluster α → Prop

def sub {α : Type} (a b : Cluster α) : Prop := ∀ x, a x → b x
def strict {α : Type} (a b : Cluster α) : Prop := sub a b ∧ ¬ sub b a
def apart {α : Type} (a b : Cluster α) : Prop := ∀ x, a x → b x → False
def joinC {α : Type} (a b : Cluster α) : Cluster α := fun x => a x ∨ b x
def minus {α : Type} (a b : Cluster α) : Cluster α := fun x => a x ∧ ¬ b x
def emptyC {α : Type} : Cluster α := fun _ => False
def fullC {α : Type} : Cluster α := fun _ => True
def nested {α : Type} (a b : Cluster α) : Prop := sub a b ∨ sub b a ∨ apart a b
def laminar {α : Type} (H : Family α) : Prop :=
  ∀ ⦃a b⦄, H a → H b → nested a b

def crosses {α : Type} (a b : Cluster α) : Prop :=
  (∃ x, a x ∧ b x) ∧ (∃ x, a x ∧ ¬ b x) ∧ (∃ x, b x ∧ ¬ a x)

def displays {α : Type} (H : Family α) (s : Cluster α) : Prop :=
  ∃ g b, H g ∧ H b ∧ sub b g ∧ s = minus g b
def fits {α : Type} (H F : Family α) : Prop := ∀ ⦃s⦄, F s → displays H s
def closed {α : Type} (H F : Family α) : Prop :=
  ∀ ⦃c s⦄, H c → F s → crosses c s → H (joinC c s) ∧ H (minus c s)

theorem sub.trans {α : Type} {a : Cluster α} {b : Cluster α} {c : Cluster α} (h : sub a b) (k : sub b c) : sub a c :=
  fun x hx => k x (h x hx)

theorem nested.symm {α : Type} {a : Cluster α} {b : Cluster α} (h : nested a b) : nested b a := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (fun x y z => h x z y))

theorem noncross {α : Type} {a : Cluster α} {b : Cluster α} (h : ¬ crosses a b) : nested a b := by
  classical
  by_cases u : sub a b
  · exact Or.inl u
  by_cases v : sub b a
  · exact Or.inr (Or.inl v)
  right
  right
  intro x hx hy
  apply h
  refine ⟨⟨x,hx,hy⟩,?_,?_⟩
  · exact Classical.byContradiction (fun k =>
      u (fun i hi => Classical.byContradiction (fun hj => k ⟨i,hi,hj⟩)))
  · exact Classical.byContradiction (fun k =>
      v (fun i hi => Classical.byContradiction (fun hj => k ⟨i,hi,hj⟩)))

/-- The two proposed clades have to be in every display containing c. -/
theorem forced {α : Type} {c : Cluster α} {s : Cluster α} {H : Family α} (hl : laminar H) (hc : H c) (hs : displays H s)
    (h : crosses c s) : H (joinC c s) ∧ H (minus c s) := by
  classical
  rcases hs with ⟨g,b,hg,hb,hbg,rfl⟩
  rcases h with ⟨⟨x,cx,gx,nbx⟩,⟨y,cy,nsy⟩,⟨z,⟨gz,nbz⟩,ncz⟩⟩
  have cg : sub c g := by
    rcases hl hc hg with u | u | u
    · exact u
    · exact False.elim (ncz (u z gz))
    · exact False.elim (u x cx gx)
  have by' : b y := Classical.byContradiction (fun nby => nsy ⟨cg y cy,nby⟩)
  have bc : sub b c := by
    rcases hl hb hc with u | u | u
    · exact u
    · exact False.elim (nbx (u x cx))
    · exact False.elim (u y by' cy)
  have eqG : joinC c (minus g b) = g := by
    funext i
    apply propext
    constructor
    · intro h
      exact h.elim (cg i) (fun k => k.1)
    · intro gi
      by_cases bi : b i
      · exact Or.inl (bc i bi)
      · exact Or.inr ⟨gi,bi⟩
  have eqB : minus c (minus g b) = b := by
    funext i
    apply propext
    constructor
    · exact fun h => Classical.byContradiction (fun nbi => h.2 ⟨cg i h.1,nbi⟩)
    · exact fun bi => ⟨bc i bi,fun k => k.2 bi⟩
  rw [eqG,eqB]
  exact ⟨hg,hb⟩

theorem closed_of_fits {α : Type} {H : Family α} {F : Family α} (hl : laminar H) (hf : fits H F) : closed H F :=
  fun _ _ hc hs hx => forced hl hc (hf hs) hx

/-- Leaves in a common proper subclade of a belong to the same child of a. -/
def sameChild {α : Type} (H : Family α) (a : Cluster α) (x y : α) : Prop :=
  x = y ∨ ∃ b, H b ∧ strict b a ∧ b x ∧ b y

noncomputable def rep {α : Type} (H : Family α) (a : Cluster α) (x : α) : α :=
  Classical.choose (show ∃ y, sameChild H a x y from ⟨x,Or.inl rfl⟩)

theorem rep_spec {α : Type} (H : Family α) (a : Cluster α) (x : α) :
    sameChild H a x (rep H a x) :=
  Classical.choose_spec (show ∃ y, sameChild H a x y from ⟨x,Or.inl rfl⟩)

theorem sameChild_move {α : Type} {a : Cluster α} {b : Cluster α} {H : Family α} (hl : laminar H) (hb : H b) (hba : strict b a)
    {x y z : α} (bx : b x) (by' : b y) (h : sameChild H a x z) :
    sameChild H a y z := by
  rcases h with rfl | ⟨d,hd,hda,dx,dz⟩
  · exact Or.inr ⟨b,hb,hba,by',bx⟩
  rcases hl hb hd with u | u | u
  · exact Or.inr ⟨d,hd,hda,u y by',dz⟩
  · exact Or.inr ⟨b,hb,hba,by',u z dz⟩
  · exact False.elim (u x bx dx)

theorem rep_equal {α : Type} {a : Cluster α} {b : Cluster α} {H : Family α} (hl : laminar H) (hb : H b) (hba : strict b a)
    {x y : α} (bx : b x) (by' : b y) : rep H a x = rep H a y := by
  have eq : sameChild H a x = sameChild H a y := by
    funext z
    exact propext ⟨sameChild_move hl hb hba bx by',sameChild_move hl hb hba by' bx⟩
  unfold rep
  simp only [eq]

def liftC {α : Type} (H : Family α) (a t : Cluster α) : Cluster α :=
  fun x => a x ∧ t (rep H a x)

def expand {α : Type} (H T : Family α) : Family α :=
  fun u => ∃ a t, H a ∧ T t ∧ u = liftC H a t

theorem lift_nested {α : Type} {b : Cluster α} {c : Cluster α} (H : Family α) (a : Cluster α) (h : nested b c) :
    nested (liftC H a b) (liftC H a c) := by
  rcases h with h | h | h
  · exact Or.inl (fun _ hx => ⟨hx.1,h _ hx.2⟩)
  · exact Or.inr (Or.inl (fun _ hx => ⟨hx.1,h _ hx.2⟩))
  · exact Or.inr (Or.inr (fun _ hx hy => h _ hx.2 hy.2))

theorem lift_below {α : Type} {a : Cluster α} {b : Cluster α} {H : Family α} (hl : laminar H) (hb : H b) (hba : strict b a)
    (u v : Cluster α) : nested (liftC H b u) (liftC H a v) := by
  classical
  by_cases h : ∃ x, b x ∧ v (rep H a x)
  · obtain ⟨x,bx,vx⟩ := h
    left
    intro y hy
    have e := rep_equal hl hb hba bx hy.1
    exact ⟨hba.1 y hy.1,e ▸ vx⟩
  · exact Or.inr (Or.inr (fun x hx hy => h ⟨x,hx.1,hy.2⟩))

theorem expand_laminar {α : Type} {H : Family α} {T : Family α} (hl : laminar H) (tl : laminar T) :
    laminar (expand H T) := by
  classical
  rintro _ _ ⟨a,u,ha,hu,rfl⟩ ⟨b,v,hb,hv,rfl⟩
  rcases hl ha hb with ab | ba | d
  · by_cases ba : sub b a
    · have e : a = b := funext (fun x => propext ⟨ab x,ba x⟩)
      subst b
      exact lift_nested H a (tl hu hv)
    · exact lift_below hl ha ⟨ab,ba⟩ u v
  · by_cases ab : sub a b
    · have e : a = b := funext (fun x => propext ⟨ab x,ba x⟩)
      subst b
      exact lift_nested H a (tl hu hv)
    · exact nested.symm (lift_below hl hb ⟨ba,ab⟩ v u)
  · exact Or.inr (Or.inr (fun x hx hy => d x hx.1 hy.1))

theorem expand_keeps {α : Type} {a : Cluster α} {H : Family α} {T : Family α} (ht : T fullC) (ha : H a) : expand H T a := by
  refine ⟨a,fullC,ha,ht,?_⟩
  funext i
  exact propext ⟨fun h => ⟨h,True.intro⟩,fun h => h.1⟩

def leastAbove {α : Type} (H : Family α) (s a : Cluster α) : Prop :=
  H a ∧ sub s a ∧ ∀ ⦃b⦄, H b → sub s b → sub a b

/-- Find a minimum container for a nonempty support in a finite hierarchy. -/
theorem least_list {α : Type} {a : Cluster α} {s : Cluster α} {H : Family α} (hl : laminar H) (hs : ∃ x, s x)
    (l : List (Cluster α)) (ha : H a) (sa : sub s a) :
    ∃ b, H b ∧ sub s b ∧ sub b a ∧
        ∀ c ∈ l, H c → sub s c → sub b c := by
  classical
  induction l generalizing a with
  | nil =>
    exact ⟨a,ha,sa,fun _ h => h,by intro c hc; cases hc⟩
  | cons c l ih =>
    have step : ∃ d, H d ∧ sub s d ∧ sub d a ∧ (H c → sub s c → sub d c) := by
      by_cases good : H c ∧ sub s c
      · rcases hl ha good.1 with ac | ca | dis
        · exact ⟨a,ha,sa,fun _ h => h,fun _ _ => ac⟩
        · exact ⟨c,good.1,good.2,ca,fun _ _ _ h => h⟩
        · obtain ⟨x,hx⟩ := hs
          exact False.elim (dis x (sa x hx) (good.2 x hx))
      · exact ⟨a,ha,sa,fun _ h => h,fun hc sc => False.elim (good ⟨hc,sc⟩)⟩
    obtain ⟨d,hd,sd,da,dc⟩ := step
    obtain ⟨b,hb,sb,bd,small⟩ := ih hd sd
    refine ⟨b,hb,sb,bd.trans da,?_⟩
    intro u hu hU su
    rcases List.mem_cons.mp hu with rfl | mem
    · exact bd.trans (dc hU su)
    · exact small u mem hU su

def finiteFamily {α : Type} (H : Family α) : Prop :=
  ∃ l : List (Cluster α), ∀ ⦃a⦄, H a → a ∈ l

theorem least_exists {α : Type} {s : Cluster α} {H : Family α} (hl : laminar H) (ht : H fullC) (hf : finiteFamily H)
    (hs : ∃ x, s x) : ∃ a, leastAbove H s a := by
  obtain ⟨l,mem⟩ := hf
  obtain ⟨a,ha,sa,_,small⟩ := least_list hl hs l ht (fun _ _ => True.intro)
  exact ⟨a,ha,sa,fun b hb sb => small b (mem hb) hb sb⟩

/-- A support crossing no clade is constant on the children of its least container. -/
theorem lift_exact {α : Type} {a : Cluster α} {s : Cluster α} {H : Family α} (ha : leastAbove H s a)
    (hn : ∀ ⦃d⦄, H d → ¬ crosses d s) : s = liftC H a s := by
  funext x
  apply propext
  change s x ↔ a x ∧ s (rep H a x)
  have same : s x ↔ s (rep H a x) := by
    rcases rep_spec H a x with e | ⟨d,hd,da,dx,dy⟩
    · exact iff_of_eq (congrArg s e)
    rcases noncross (hn hd) with ds | sd | dis
    · exact ⟨fun _ => ds _ dy,fun _ => ds _ dx⟩
    · exact False.elim (da.2 (ha.2.2 hd sd))
    · exact ⟨fun sx => False.elim (dis x dx sx),fun sy => False.elim (dis _ dy sy)⟩
  exact ⟨fun sx => ⟨ha.2.1 _ sx,same.mp sx⟩,fun h => same.mpr h.2⟩

theorem lift_display {α : Type} {a : Cluster α} {s : Cluster α} {H : Family α} {T : Family α} (ha : H a) (hs : displays T s) :
    displays (expand H T) (liftC H a s) := by
  rcases hs with ⟨g,b,hg,hb,bg,rfl⟩
  refine ⟨liftC H a g,liftC H a b,⟨a,g,ha,hg,rfl⟩,⟨a,b,ha,hb,rfl⟩,
    fun _ h => ⟨h.1,bg _ h.2⟩,?_⟩
  funext i
  apply propext
  constructor
  · exact fun h => ⟨⟨h.1,h.2.1⟩,fun k => h.2.2 k.2⟩
  · exact fun h => ⟨h.1.1,h.1.2,fun k => h.2 ⟨h.1.1,k⟩⟩

theorem crossed_display {α : Type} {c : Cluster α} {s : Cluster α} {H : Family α} {F : Family α} (hc : H c) (hs : F s) (cl : closed H F)
    (x : crosses c s) : displays H s := by
  obtain ⟨hg,hb⟩ := cl hc hs x
  refine ⟨_,_,hg,hb,fun _ h => Or.inl h.1,?_⟩
  funext i
  apply propext
  constructor
  · exact fun h => ⟨Or.inr h,fun k => k.2 h⟩
  · intro h
    rcases h.1 with ci | si
    · exact Classical.byContradiction (fun ns => h.2 ⟨ci,ns⟩)
    · exact si

theorem expand_fits {α : Type} {H : Family α} {T : Family α} {F : Family α} (hl : laminar H) (ht : H fullC) (hf : finiteFamily H)
    (cl : closed H F) (tt : T fullC) (tf : fits T F) : fits (expand H T) F := by
  classical
  intro s hs
  by_cases h : ∃ c, H c ∧ crosses c s
  · obtain ⟨c,hc,x⟩ := h
    obtain ⟨g,b,hg,hb,bg,e⟩ := crossed_display hc hs cl x
    exact ⟨g,b,expand_keeps tt hg,expand_keeps tt hb,bg,e⟩
  have hn : ∀ ⦃d⦄, H d → ¬ crosses d s := fun d hd x => h ⟨d,hd,x⟩
  by_cases p : ∃ x, s x
  · obtain ⟨a,ha⟩ := least_exists hl ht hf p
    have good := lift_display ha.1 (tf hs)
    exact (lift_exact ha hn).symm ▸ good
  · refine ⟨fullC,fullC,expand_keeps tt ht,expand_keeps tt ht,fun _ u => u,?_⟩
    funext x
    exact propext ⟨fun sx => False.elim (p ⟨x,sx⟩),fun u => False.elim (u.2 u.1)⟩

/-- Any closed finite laminar family can be imposed on a yes-instance. -/
theorem extension {α : Type} {H : Family α} {T : Family α} {F : Family α} (hl : laminar H) (ht : H fullC) (hf : finiteFamily H)
    (cl : closed H F) (tl : laminar T) (tt : T fullC) (tf : fits T F) :
    ∃ K : Family α, laminar K ∧ (∀ ⦃a⦄, H a → K a) ∧ fits K F :=
  ⟨expand H T,expand_laminar hl tl,fun _ ha => expand_keeps tt ha,
   expand_fits hl ht hf cl tt tf⟩

end DolloClosure

namespace DolloClosure

def contains {α : Type} (K H : Family α) : Prop := ∀ ⦃d⦄, H d → K d

def singletonC {α : Type} (x : α) : Cluster α := fun y => y = x

def anchors {α : Type} (H : Family α) : Prop :=
  H fullC ∧ H emptyC ∧ ∀ x, H (singletonC x)

def feasible {α : Type} (F : Family α) : Prop :=
  ∃ T, finiteFamily T ∧ laminar T ∧ anchors T ∧ fits T F

def valid {α : Type} (H F : Family α) : Prop :=
  finiteFamily H ∧ laminar H ∧ anchors H ∧ closed H F

theorem finite_expand {α : Type} {H : Family α} {T : Family α} (hf : finiteFamily H) (tf : finiteFamily T) :
    finiteFamily (expand H T) := by
  obtain ⟨xs,hx⟩ := hf
  obtain ⟨ys,hy⟩ := tf
  refine ⟨xs.flatMap (fun a => ys.map (liftC H a)),?_⟩
  rintro _ ⟨a,t,ha,ht,rfl⟩
  exact List.mem_flatMap.mpr ⟨a,hx ha,List.mem_map.mpr ⟨t,hy ht,rfl⟩⟩

theorem supported {α : Type} {H : Family α} {F : Family α} (hv : valid H F) (yes : feasible F) :
    ∃ K, finiteFamily K ∧ laminar K ∧ contains K H ∧ fits K F := by
  obtain ⟨hf,hl,ha,cl⟩ := hv
  obtain ⟨T,tf,tl,ta,fit⟩ := yes
  exact ⟨expand H T,finite_expand hf tf,expand_laminar hl tl,
    fun _ h => expand_keeps ta.1 h,expand_fits hl ha.1 hf cl ta.1 fit⟩

/-- A finite strict transitive order has a minimal element below a given point. -/
theorem minimal_aux {β : Type} (r : β → β → Prop)
    (tr : ∀ ⦃x y z⦄, r x y → r y z → r x z) (ir : ∀ x, ¬ r x x)
    (p : β → Prop) (l : List β) {x : β} (px : p x) :
    ∃ y, p y ∧ (y = x ∨ r y x) ∧ ∀ z ∈ l, p z → ¬ r z y := by
  classical
  induction l generalizing x with
  | nil => exact ⟨x,px,Or.inl rfl,by intro z hz; cases hz⟩
  | cons a l ih =>
    by_cases good : p a ∧ r a x
    · obtain ⟨y,py,h,m⟩ := ih good.1
      refine ⟨y,py,Or.inr ?_,?_⟩
      · rcases h with rfl | ya
        · exact good.2
        · exact tr ya good.2
      · intro z hz pz zy
        rcases List.mem_cons.mp hz with rfl | mem
        · rcases h with rfl | ya
          · exact ir _ zy
          · exact ir _ (tr zy ya)
        · exact m z mem pz zy
    · obtain ⟨y,py,h,m⟩ := ih px
      refine ⟨y,py,h,?_⟩
      intro z hz pz zy
      rcases List.mem_cons.mp hz with rfl | mem
      · apply good
        refine ⟨pz,?_⟩
        rcases h with rfl | yx
        · exact zy
        · exact tr zy yx
      · exact m z mem pz zy

theorem strict.trans {α : Type} {a : Cluster α} {b : Cluster α} {c : Cluster α} (ab : strict a b) (bc : strict b c) : strict a c :=
  ⟨ab.1.trans bc.1,fun ca => ab.2 (bc.1.trans ca)⟩

theorem strict_irrefl {α : Type} (a : Cluster α) : ¬ strict a a := fun h => h.2 h.1

theorem below_missing {α : Type} {H : Family α} {K : Family α} {a : Cluster α} (kf : finiteFamily K) (ka : K a) (na : ¬ H a) :
    ∃ d, K d ∧ ¬ H d ∧ ∀ ⦃e⦄, K e → strict e d → H e := by
  classical
  obtain ⟨l,mem⟩ := kf
  obtain ⟨d,⟨kd,nd⟩,_,m⟩ :=
    minimal_aux strict (fun _ _ _ => strict.trans) strict_irrefl
      (fun x => K x ∧ ¬ H x) l (x := a) ⟨ka,na⟩
  exact ⟨d,kd,nd,fun e ke ed => Classical.byContradiction
    (fun ne => m e (mem ke) ⟨ke,ne⟩ ed)⟩

def maximalWithin {α : Type} (H : Family α) (c a : Cluster α) : Prop :=
  H a ∧ sub a c ∧ ∀ ⦃d⦄, H d → sub d c → sub a d → sub d a

theorem choose_part {α : Type} {H : Family α} {c : Cluster α} (hf : finiteFamily H) (ha : anchors H) {x : α} (cx : c x) :
    ∃ d, maximalWithin H c d ∧ d x := by
  classical
  obtain ⟨l,mem⟩ := hf
  have single : sub (singletonC x) c := by
    intro y hy
    change y=x at hy
    exact hy.symm ▸ cx
  obtain ⟨d,⟨hd,dc,dx⟩,_,m⟩ :=
    minimal_aux (fun (a b : Cluster α) => strict b a)
      (fun _ _ _ u v => strict.trans v u) strict_irrefl
      (fun z => H z ∧ sub z c ∧ z x) l (x := singletonC x) ⟨ha.2.2 x,single,rfl⟩
  refine ⟨d,⟨hd,dc,?_⟩,dx⟩
  intro b hb bc db
  exact Classical.byContradiction (fun nbd =>
    m b (mem hb) ⟨hb,bc,db x dx⟩ ⟨db,nbd⟩)

theorem sub_equal {α : Type} {a : Cluster α} {b : Cluster α} (ab : sub a b) (ba : sub b a) : a = b :=
  funext (fun x => propext ⟨ab x,ba x⟩)

theorem maximal_split {α : Type} {H : Family α} {a : Cluster α} {b : Cluster α} {c : Cluster α} (hl : laminar H) (ma : maximalWithin H c a)
    (hb : H b) (bc : sub b c) : sub b a ∨ apart a b := by
  rcases hl ma.1 hb with ab | ba | d
  · exact Or.inl (ma.2.2 hb bc ab)
  · exact Or.inl ba
  · exact Or.inr d
end DolloClosure

namespace DolloClosure

def add {α : Type} (H : Family α) (a : Cluster α) : Family α :=
  fun b => H b ∨ b = a

theorem add_laminar {α : Type} {K : Family α} {a : Cluster α} (kl : laminar K) (ok : ∀ ⦃d⦄, K d → nested a d) :
    laminar (add K a) := by
  intro u v hu hv
  rcases hu with uK | rfl
  · rcases hv with vK | rfl
    · exact kl uK vK
    · exact (ok uK).symm
  · rcases hv with vK | rfl
    · exact ok vK
    · exact Or.inl (fun _ h => h)

theorem add_finite {α : Type} {K : Family α} (kf : finiteFamily K) (a : Cluster α) : finiteFamily (add K a) := by
  obtain ⟨l,mem⟩ := kf
  refine ⟨a::l,?_⟩
  intro d hd
  rcases hd with kd | rfl
  · exact List.mem_cons.mpr (Or.inr (mem kd))
  · exact List.mem_cons.mpr (Or.inl rfl)

theorem contains.fit {α : Type} {H : Family α} {K : Family α} {F : Family α} (u : contains K H) (h : fits H F) : fits K F := by
  intro s hs
  obtain ⟨g,b,hg,hb,bg,e⟩ := h hs
  exact ⟨g,b,u hg,u hb,bg,e⟩

theorem contains.anchor {α : Type} {H : Family α} {K : Family α} (u : contains K H) (h : anchors H) : anchors K :=
  ⟨u h.1,u h.2.1,fun x => u (h.2.2 x)⟩

/-- A trial is possible if its initial requirements have a closed laminar extension. -/
def possible {α : Type} (H F : Family α) (c : Cluster α) : Prop :=
  ∃ U, valid U F ∧ contains U H ∧ U c

theorem pair_nested {α : Type} {H : Family α} {K : Family α} {a : Cluster α} {b : Cluster α} {c : Cluster α} (hl : laminar H) (kl : laminar K)
    (kc : K c) (small : ∀ ⦃d⦄, K d → strict d c → H d)
    (ma : maximalWithin H c a) (mb : maximalWithin H c b) :
    ∀ ⦃d⦄, K d → nested (joinC a b) d := by
  classical
  have jc : sub (joinC a b) c := fun i hi => hi.elim (ma.2.1 i) (mb.2.1 i)
  intro d kd
  by_cases cd : sub c d
  · exact Or.inl (jc.trans cd)
  rcases kl kc kd with u | dc | dis
  · exact False.elim (cd u)
  · have hd := small kd ⟨dc,cd⟩
    rcases maximal_split hl ma hd dc with da | ad
    · exact Or.inr (Or.inl (fun i hi => Or.inl (da i hi)))
    rcases maximal_split hl mb hd dc with db | bd
    · exact Or.inr (Or.inl (fun i hi => Or.inr (db i hi)))
    · exact Or.inr (Or.inr (fun i hi di =>
        hi.elim (fun ai => ad i ai di) (fun bi => bd i bi di)))
  · exact Or.inr (Or.inr (fun i hi di => dis i (jc i hi) di))

theorem pick_two {α : Type} {H : Family α} {c : Cluster α} (hf : finiteFamily H) (ha : anchors H) (hl : laminar H)
    (miss : ¬ H c) :
    ∃ a b, maximalWithin H c a ∧ maximalWithin H c b ∧
      apart a b ∧ ¬ H (joinC a b) := by
  classical
  have nonempty : ∃ x, c x := by
    apply Classical.byContradiction
    intro e
    have ce : c = emptyC := sub_equal
      (fun i hi => False.elim (e ⟨i,hi⟩)) (fun _ h => False.elim h)
    exact miss (ce.symm ▸ ha.2.1)
  obtain ⟨x,cx⟩ := nonempty
  obtain ⟨a,ma,_⟩ := choose_part hf ha cx
  have outside : ∃ y, c y ∧ ¬ a y := by
    apply Classical.byContradiction
    intro no
    have ca : sub c a := fun i ci =>
      Classical.byContradiction (fun ni => no ⟨i,ci,ni⟩)
    have ac := sub_equal ma.2.1 ca
    exact miss (ac ▸ ma.1)
  obtain ⟨y,cy,ny⟩ := outside
  obtain ⟨b,mb,by'⟩ := choose_part hf ha cy
  rcases maximal_split hl ma mb.1 mb.2.1 with ba | dis
  · exact False.elim (ny (ba y by'))
  refine ⟨a,b,ma,mb,dis,?_⟩
  intro h
  have jc : sub (joinC a b) c := fun i hi => hi.elim (ma.2.1 i) (mb.2.1 i)
  have ja := ma.2.2 h jc (fun _ ai => Or.inl ai)
  exact ny (ja y (Or.inr by'))

/-- Scan all disjoint pairs whose union is new. If H does not yet display F,
at least one trial must succeed on a feasible input. No binary-tree hypothesis. -/
theorem progress {α : Type} {H : Family α} {F : Family α} (hv : valid H F) (yes : feasible F) (need : ¬ fits H F) :
    ∃ a b, H a ∧ H b ∧ apart a b ∧ ¬ H (joinC a b) ∧
      possible H F (joinC a b) := by
  classical
  obtain ⟨K,kf,kl,kh,fit⟩ := supported hv yes
  have extra : ∃ d, K d ∧ ¬ H d := by
    apply Classical.byContradiction
    intro no
    have incl : contains H K :=
      fun d kd => Classical.byContradiction (fun nd => no ⟨d,kd,nd⟩)
    exact need (incl.fit fit)
  obtain ⟨d,kd,nd⟩ := extra
  obtain ⟨c,kc,nc,small⟩ := below_missing kf kd nd
  obtain ⟨a,b,ma,mb,dis,new⟩ := pick_two hv.1 hv.2.2.1 hv.2.1 nc
  have al := add_laminar kl (pair_nested hv.2.1 kl kc small ma mb)
  have incl : contains (add K (joinC a b)) K := fun _ u => Or.inl u
  have inclH : contains (add K (joinC a b)) H := fun _ u => incl (kh u)
  have av : valid (add K (joinC a b)) F :=
    ⟨add_finite kf _,al,inclH.anchor hv.2.2.1,closed_of_fits al (incl.fit fit)⟩
  exact ⟨a,b,ma.1,mb.1,dis,new,_,av,inclH,Or.inr rfl⟩

end DolloClosure

namespace DolloClosure

theorem contains.trans {α : Type} {H : Family α} {K : Family α} {U : Family α} (uk : contains U K) (kh : contains K H) : contains U H :=
  fun _ h => uk (kh h)

theorem contains.refl {α : Type} (H : Family α) : contains H H := fun _ h => h

theorem sub_laminar {α : Type} {H : Family α} {K : Family α} (kh : contains K H) (kl : laminar K) : laminar H :=
  fun _ _ ha hb => kl (kh ha) (kh hb)

theorem add_contains {α : Type} (H : Family α) (c : Cluster α) : contains (add H c) H :=
  fun _ h => Or.inl h

theorem contains_add {α : Type} {H : Family α} {K : Family α} {c : Cluster α} (kh : contains K H) (kc : K c) : contains K (add H c) := by
  intro a ha
  rcases ha with h | rfl
  · exact kh h
  · exact kc

def forceBoth {α : Type} (H : Family α) (c s : Cluster α) : Family α :=
  add (add H (joinC c s)) (minus c s)

/-- A finite record of a closure trial. One may choose any missing consequence. -/
inductive Trial {α : Type} (F : Family α) : Family α → Option (Family α) → Prop where
  | reject {H : Family α} : (¬ laminar H) → Trial F H none
  | accept {H : Family α} : laminar H → closed H F → Trial F H (some H)
  | force {H : Family α} {c s : Cluster α} {out : Option (Family α)} :
      H c → F s → crosses c s →
      (¬ (H (joinC c s) ∧ H (minus c s))) →
      Trial F (forceBoth H c s) out → Trial F H out

def trialSpec {α : Type} (F H : Family α) : Option (Family α) → Prop
  | none => ∀ ⦃U⦄, laminar U → closed U F → contains U H → False
  | some K => laminar K ∧ closed K F ∧ contains K H ∧ (finiteFamily H → finiteFamily K)

theorem trial_correct {α : Type} {F : Family α} {H : Family α} {out : Option (Family α)} (t : Trial F H out) :
    trialSpec F H out := by
  induction t with
  | reject no =>
    exact fun _ ul _ uh => no (sub_laminar uh ul)
  | @accept H hl cl => exact ⟨hl,cl,contains.refl H,fun g => g⟩
  | @force H c s out hc fs cr _ _ ih =>
    cases out with
    | none =>
      intro U ul cl uh
      have pair := cl (uh hc) fs cr
      exact ih ul cl (contains_add (contains_add uh pair.1) pair.2)
    | some K =>
      have kh : contains (forceBoth H c s) H :=
        (add_contains _ _).trans (add_contains _ _)
      exact ⟨ih.1,ih.2.1,ih.2.2.1.trans kh,fun hf =>
        ih.2.2.2 (add_finite (add_finite hf _) _)⟩

theorem reject_impossible {α : Type} {F : Family α} {H : Family α} {c : Cluster α} (t : Trial F (add H c) none) (p : possible H F c) : False := by
  obtain ⟨U,uv,uh,uc⟩ := p
  exact trial_correct t uv.2.1 uv.2.2.2 (contains_add uh uc)

theorem step_valid {α : Type} {F : Family α} {H : Family α} {K : Family α} {c : Cluster α} (hv : valid H F) (t : Trial F (add H c) (some K)) :
    valid K F ∧ contains K H ∧ K c := by
  obtain ⟨kl,kc,ka,kf⟩ := trial_correct t
  have kh := ka.trans (add_contains H c)
  exact ⟨⟨kf (add_finite hv.1 c),kl,kh.anchor hv.2.2.1,kc⟩,kh,ka (Or.inr rfl)⟩

def pair {α : Type} (H : Family α) (a b : Cluster α) : Prop :=
  H a ∧ H b ∧ apart a b ∧ ¬ H (joinC a b)

/-- Scan disjoint clade pairs with new union. Stop early if the current
hierarchy already displays all columns. Only a successful trial is committed. -/
inductive Run {α : Type} (F : Family α) : Family α → Bool → Prop where
  | done {H : Family α} : fits H F → Run F H true
  | blocked {H : Family α} : (¬ fits H F) →
      (∀ a b, pair H a b → Trial F (add H (joinC a b)) none) → Run F H false
  | commit {H K : Family α} {a b : Cluster α} {v : Bool} :
      pair H a b → Trial F (add H (joinC a b)) (some K) → Run F K v → Run F H v

/-- For every finite run, the decision is correct and independent of trial order. -/
theorem run_correct {α : Type} {F : Family α} {H : Family α} {v : Bool} (r : Run F H v) (hv : valid H F) :
    v = true ↔ feasible F := by
  induction r with
  | @done H fit => exact ⟨fun _ => ⟨H,hv.1,hv.2.1,hv.2.2.1,fit⟩,fun _ => rfl⟩
  | blocked need no =>
    constructor
    · intro e
      cases e
    · intro yes
      obtain ⟨a,b,ha,hb,dis,new,p⟩ := progress hv yes need
      exact False.elim (reject_impossible (no a b ⟨ha,hb,dis,new⟩) p)
  | commit _ t _ ih => exact ih (step_valid hv t).1

end DolloClosure

-- Bounds

/- A polynomial bound on the number of successful additions. Every nonempty
clade is the least containing clade of two of its leaves, allowing repeats. -/
namespace DolloClosure
open Classical

def key {α : Type} (H : Family α) (c : Cluster α) : Option (α × α) → Prop
  | none => c = emptyC
  | some (x,y) => c x ∧ c y ∧ ∀ ⦃d⦄, H d → d x → d y → sub c d

theorem unique_key {α : Type} {H : Family α} {a : Cluster α} {b : Cluster α} {p : Option (α × α)}
    (ha : H a) (hb : H b) (ka : key H a p) (kb : key H b p) : a=b := by
  cases p with
  | none => exact Eq.trans ka (Eq.symm kb)
  | some p =>
    rcases p with ⟨x,y⟩
    exact sub_equal (ka.2.2 hb kb.1 kb.2.1) (kb.2.2 ha ka.1 ka.2.1)

theorem pair_key {α : Type} {H : Family α} {c : Cluster α} (hf : finiteFamily H) (hl : laminar H) (hc : H c) :
    ∃ p, key H c p := by
  by_cases ex : ∃ x, c x
  · obtain ⟨x,cx⟩ := ex
    by_cases lower : ∃ d, H d ∧ strict d c ∧ d x
    · obtain ⟨d,hd,dc,dx⟩ := lower
      obtain ⟨l,mem⟩ := hf
      obtain ⟨e,⟨he,ec,ex'⟩,_,maxe⟩ :=
        minimal_aux (fun (a b : Cluster α) => strict b a)
          (fun _ _ _ u v => strict.trans v u) strict_irrefl
          (fun z => H z ∧ strict z c ∧ z x) l (x := d) ⟨hd,dc,dx⟩
      have outside : ∃ y, c y ∧ ¬e y :=
        Classical.byContradiction (fun no => ec.2
          (fun y cy => Classical.byContradiction (fun ny => no ⟨y,cy,ny⟩)))
      obtain ⟨y,cy,ny⟩ := outside
      refine ⟨some (x,y),cx,cy,?_⟩
      intro u hu ux uy
      by_cases cu : sub c u
      · exact cu
      have uc : strict u c := by
        rcases hl hc hu with q | q | q
        · exact False.elim (cu q)
        · exact ⟨q,cu⟩
        · exact False.elim (q x cx ux)
      have ue : ¬ sub u e := fun q => ny (q y uy)
      rcases hl he hu with q | q | q
      · exact False.elim (maxe u (mem hu) ⟨hu,uc,ux⟩ ⟨q,ue⟩)
      · exact False.elim (ue q)
      · exact False.elim (q x ex' ux)
    · refine ⟨some (x,x),cx,cx,?_⟩
      intro d hd dx _
      by_cases cd : sub c d
      · exact cd
      rcases hl hc hd with q | q | q
      · exact q
      · exact False.elim (lower ⟨d,hd,⟨q,cd⟩,dx⟩)
      · exact False.elim (q x cx dx)
  · exact ⟨none,sub_equal (fun x hx => False.elim (ex ⟨x,hx⟩)) (fun _ h => False.elim h)⟩

noncomputable def count {α : Type} [Fintype α] (H : Family α) : Nat := Fintype.card {c // H c}

theorem finite_all {α : Type} [Fintype α] (H : Family α) : finiteFamily H := by
  refine ⟨(Finset.univ : Finset (Cluster α)).toList,?_⟩
  intro c _
  exact Finset.mem_toList.mpr (Finset.mem_univ c)

theorem count_le {α : Type} {H : Family α} [Fintype α] (hl : laminar H) :
    count H ≤ Fintype.card α * Fintype.card α + 1 := by
  let f : {c // H c} → Option (α × α) :=
    fun d => Classical.choose (pair_key (finite_all H) hl d.property)
  have inj : Function.Injective f := by
    intro a b e
    have ka : key H a.val (f a) :=
      Classical.choose_spec (pair_key (finite_all H) hl a.property)
    have kb : key H b.val (f b) :=
      Classical.choose_spec (pair_key (finite_all H) hl b.property)
    rw [e] at ka
    exact Subtype.ext (unique_key a.property b.property ka kb)
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_option,Fintype.card_prod] at h
  exact h

theorem count_lt {α : Type} {H : Family α} {K : Family α} {c : Cluster α} [Fintype α] (kh : contains K H) (kc : K c) (nc : ¬ H c) :
    count H < count K := by
  let f : {d // H d} → {d // K d} := fun d => ⟨d.val,kh d.property⟩
  apply Fintype.card_lt_of_injective_not_surjective f
  · exact fun a b h => Subtype.ext (congrArg (fun z : {d // K d} => z.val) h)
  · intro surj
    obtain ⟨d,e⟩ := surj ⟨c,kc⟩
    have dc : d.val = c := congrArg (fun z : {d // K d} => z.val) e
    exact nc (dc ▸ d.property)

theorem force_increases {α : Type} {H : Family α} {a : Cluster α} {c : Cluster α} [Fintype α] (h : ¬ (H (joinC c a) ∧ H (minus c a))) :
    count H < count (forceBoth H c a) := by
  have incl : contains (forceBoth H c a) H :=
    (add_contains _ _).trans (add_contains _ _)
  by_cases u : H (joinC c a)
  · exact count_lt incl (c := minus c a) (Or.inr rfl) (fun v => h ⟨u,v⟩)
  · exact count_lt incl (c := joinC c a) (Or.inl (Or.inr rfl)) u

end DolloClosure

namespace DolloClosure
open Classical

def cap (α : Type) [Fintype α] : Nat := Fintype.card α * Fintype.card α + 1

/-- Even a choice of consequences made without a display always reaches a result. -/
theorem trial_exists {α : Type} [Fintype α] {H : Family α} (F : Family α) (fuel : Nat) (enough : cap α < fuel + count H) :
    ∃ o, Trial F H o := by
  induction fuel generalizing H with
  | zero =>
    exact ⟨none,Trial.reject (fun hl =>
      (Nat.not_lt_of_ge (show count H ≤ cap α from count_le hl))
        (by simpa only [Nat.zero_add] using enough))⟩
  | succ fuel ih =>
    by_cases hl : laminar H
    · by_cases cl : closed H F
      · exact ⟨some H,Trial.accept hl cl⟩
      · have missing : ∃ c s, H c ∧ F s ∧ crosses c s ∧
            ¬ (H (joinC c s) ∧ H (minus c s)) := by
          apply Classical.byContradiction
          intro no
          exact cl (fun c s hc fs cr => Classical.byContradiction
            (fun neg => no ⟨c,s,hc,fs,cr,neg⟩))
        obtain ⟨c,s,hc,fs,cr,neg⟩ := missing
        have step := force_increases neg
        obtain ⟨o,t⟩ := ih (H := forceBoth H c s) (by omega)
        exact ⟨o,Trial.force hc fs cr neg t⟩
    · exact ⟨none,Trial.reject hl⟩

theorem trial_total {α : Type} [Fintype α] (F H : Family α) : ∃ o, Trial F H o :=
  trial_exists F (cap α + 1) (by omega)

theorem run_exists {α : Type} [Fintype α] {F : Family α} {H : Family α} (hv : valid H F) (fuel : Nat) (enough : cap α < fuel + count H) :
    ∃ v, Run F H v := by
  induction fuel generalizing H with
  | zero =>
    have x : count H ≤ cap α := count_le hv.2.1
    omega
  | succ fuel ih =>
    by_cases fit : fits H F
    · exact ⟨true,Run.done fit⟩
    by_cases success : ∃ a b K, pair H a b ∧ Trial F (add H (joinC a b)) (some K)
    · obtain ⟨a,b,K,ab,t⟩ := success
      obtain ⟨kv,kh,ku⟩ := step_valid hv t
      have step := count_lt kh ku ab.2.2.2
      obtain ⟨v,r⟩ := ih kv (by omega)
      exact ⟨v,Run.commit ab t r⟩
    · refine ⟨false,Run.blocked fit ?_⟩
      intro a b ab
      obtain ⟨o,t⟩ := trial_total F (add H (joinC a b))
      cases o with
      | none => exact t
      | some K => exact False.elim (success ⟨a,b,K,ab,t⟩)

def base (α : Type) : Family α :=
  fun a => a = fullC ∨ a = emptyC ∨ ∃ x, a = singletonC x

theorem base_valid {α : Type} [Fintype α] (F : Family α) : valid (base α) F := by
  have no : ∀ ⦃c s : Cluster α⦄, base α c → ¬ crosses c s := by
    intro c s hc h
    obtain ⟨⟨x,cx,sx⟩,⟨y,cy,ny⟩,⟨z,_,nz⟩⟩ := h
    rcases hc with rfl | rfl | ⟨i,rfl⟩
    · exact nz True.intro
    · exact cx
    · have xy : x=y := Eq.trans cx (Eq.symm cy)
      exact ny (xy ▸ sx)
  exact ⟨finite_all _,fun _ _ h _ => noncross (no h),
    ⟨Or.inl rfl,Or.inr (Or.inl rfl),fun x => Or.inr (Or.inr ⟨x,rfl⟩)⟩,
    fun _ _ h _ cr => False.elim (no h cr)⟩

theorem total_correct {α : Type} [Fintype α] (F : Family α) :
    ∃ v, Run F (base α) v ∧ (v = true ↔ feasible F) := by
  obtain ⟨v,r⟩ := run_exists (base_valid F) (cap α + 1) (by omega)
  exact ⟨v,r,run_correct r (base_valid F)⟩

end DolloClosure

-- Decide

/- Executable refinement of the abstract run semantics. Input and intermediate
families are lists of finite sets. The implementation never enumerates a power set. -/
namespace DolloClosure

def scan {β : Type} {γ : Type} (f : β → Option γ) : List β → Option γ
  | [] => none
  | x :: xs => match f x with
    | some y => some y
    | none => scan f xs

theorem scan_some {β : Type} {γ : Type} {f : β → Option γ} {l : List β} {y : γ}
    (e : scan f l = some y) : ∃ x ∈ l, f x = some y := by
  induction l with
  | nil => cases e
  | cons x l ih =>
    cases q : f x with
    | none =>
      obtain ⟨z,hz,fz⟩ := ih (by simpa [scan,q] using e)
      exact ⟨z,List.mem_cons.mpr (Or.inr hz),fz⟩
    | some z =>
      exact ⟨x,List.mem_cons.mpr (Or.inl rfl),by simpa [scan,q] using e⟩

theorem scan_none {β : Type} {γ : Type} {f : β → Option γ} {l : List β}
    (e : scan f l = none) : ∀ x ∈ l, f x = none := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a l ih =>
    cases q : f a with
    | some z => simp [scan,q] at e
    | none =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact q
      · exact ih (by simpa [scan,q] using e) x h

abbrev Sets (α : Type) := List (Finset α)

def clade {α : Type} (u : Finset α) : Cluster α := fun x => x ∈ u

def denote {α : Type} (l : Sets α) : Family α := fun a => ∃ u ∈ l, a = clade u

theorem clade_inj {α : Type} {u : Finset α} {v : Finset α} (eq : clade u = clade v) : u=v := by
  ext x
  exact Iff.of_eq (congrFun eq x)

@[simp] theorem denote_mem {α : Type} {u : Finset α} {l : Sets α} : denote l (clade u) ↔ u ∈ l := by
  constructor
  · rintro ⟨v,hv,e⟩
    exact (clade_inj e).symm ▸ hv
  · exact fun h => ⟨u,h,rfl⟩

theorem denote_cons {α : Type} (u : Finset α) (l : Sets α) :
    denote (u::l) = add (denote l) (clade u) := by
  funext a
  apply propext
  constructor
  · rintro ⟨v,hv,e⟩
    rcases List.mem_cons.mp hv with rfl | m
    · exact Or.inr e
    · exact Or.inl ⟨v,m,e⟩
  · rintro (⟨v,m,e⟩|e)
    · exact ⟨v,List.mem_cons.mpr (Or.inr m),e⟩
    · exact ⟨u,List.mem_cons.mpr (Or.inl rfl),e⟩

@[simp] theorem clade_union {α : Type} [DecidableEq α] (u v : Finset α) :
    clade (u ∪ v) = joinC (clade u) (clade v) :=
  funext (fun _ => propext Finset.mem_union)

@[simp] theorem clade_diff {α : Type} [DecidableEq α] (u v : Finset α) :
    clade (u \ v) = minus (clade u) (clade v) :=
  funext (fun _ => propext Finset.mem_sdiff)

def nestTest {α : Type} [DecidableEq α] (u v : Finset α) : Bool :=
  decide (u ⊆ v ∨ v ⊆ u ∨ Disjoint u v)

theorem nest_iff {α : Type} [DecidableEq α] (u v : Finset α) :
    nestTest u v = true ↔ nested (clade u) (clade v) := by
  unfold nestTest
  rw [decide_eq_true_eq]
  constructor
  · rintro (a|b|c)
    · exact Or.inl (fun _ h => a h)
    · exact Or.inr (Or.inl (fun _ h => b h))
    · exact Or.inr (Or.inr (fun _ h k => Finset.disjoint_left.mp c h k))
  · rintro (a|b|c)
    · exact Or.inl (fun _ h => a _ h)
    · exact Or.inr (Or.inl (fun _ h => b _ h))
    · exact Or.inr (Or.inr (Finset.disjoint_left.mpr (fun _ h k => c _ h k)))

def lamTest {α : Type} [DecidableEq α] (l : Sets α) : Bool := l.all (fun a => l.all (nestTest a))

theorem lam_iff {α : Type} [DecidableEq α] (l : Sets α) : lamTest l = true ↔ laminar (denote l) := by
  simp only [lamTest,List.all_eq_true,nest_iff]
  constructor
  · rintro f _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact f u hu v hv
  · exact fun f _ hu _ hv => f (denote_mem.mpr hu) (denote_mem.mpr hv)

def fitsTest {α : Type} [DecidableEq α] (l cols : Sets α) : Bool :=
  cols.all (fun s => l.any (fun g => l.any (fun b => decide (b ⊆ g ∧ s = g \ b))))

theorem fits_iff {α : Type} [DecidableEq α] (l cols : Sets α) :
    fitsTest l cols = true ↔ fits (denote l) (denote cols) := by
  simp only [fitsTest,List.all_eq_true,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro f _ ⟨s,hs,rfl⟩
    obtain ⟨g,hg,b,hb,bg,e⟩ := f s hs
    exact ⟨_,_,denote_mem.mpr hg,denote_mem.mpr hb,fun _ h => bg h,by rw [e,clade_diff]⟩
  · intro f s hs
    obtain ⟨_,_,⟨g,hg,rfl⟩,⟨b,hb,rfl⟩,bg,e⟩ := f (denote_mem.mpr hs)
    exact ⟨g,hg,b,hb,fun _ h => bg _ h,clade_inj (by rw [clade_diff]; exact e)⟩

end DolloClosure

namespace DolloClosure
def pairs {α : Type} (l r : Sets α) : List (Finset α × Finset α) :=
  l.flatMap (fun a => r.map (fun b => (a,b)))

theorem pair_mem {α : Type} {l r : Sets α} {a b : Finset α} :
    (a,b) ∈ pairs l r ↔ a ∈ l ∧ b ∈ r := by
  simp [pairs]

theorem cross_not_nested {α : Type} {c s : Cluster α} (h : crosses c s) : ¬ nested c s := by
  obtain ⟨⟨x,cx,sx⟩,⟨y,cy,ny⟩,⟨z,sz,nz⟩⟩ := h
  rintro (cs|sc|d)
  · exact ny (cs y cy)
  · exact nz (sc z sz)
  · exact d x cx sx

def demand {α : Type} [DecidableEq α] (l : Sets α) (p : Finset α × Finset α) : Option (Finset α × Finset α) :=
  if nestTest p.1 p.2 then none
  else if p.1 ∪ p.2 ∈ l ∧ p.1 \ p.2 ∈ l then none
  else some p

def missing {α : Type} [DecidableEq α] (l cols : Sets α) : Option (Finset α × Finset α) :=
  scan (demand l) (pairs l cols)

theorem missing_none {α : Type} [DecidableEq α] {l cols : Sets α} (e : missing l cols = none) :
    closed (denote l) (denote cols) := by
  rintro _ _ ⟨c,hc,rfl⟩ ⟨s,hs,rfl⟩ x
  have h := scan_none e (c,s) (pair_mem.mpr ⟨hc,hs⟩)
  have n : ¬ nestTest c s = true :=
    fun a => cross_not_nested x ((nest_iff c s).mp a)
  have both : c ∪ s ∈ l ∧ c \ s ∈ l := by
    by_contra k
    simp [demand,n,k] at h
  rw [← clade_union,← clade_diff]
  exact ⟨denote_mem.mpr both.1,denote_mem.mpr both.2⟩

theorem missing_some {α : Type} [DecidableEq α] {l cols : Sets α} {c s : Finset α}
    (e : missing l cols = some (c,s)) :
    denote l (clade c) ∧ denote cols (clade s) ∧ crosses (clade c) (clade s) ∧
    ¬ (denote l (joinC (clade c) (clade s)) ∧ denote l (minus (clade c) (clade s))) := by
  obtain ⟨⟨u,v⟩,mem,r⟩ := scan_some e
  have m := pair_mem.mp mem
  by_cases n : nestTest u v = true
  · simp [demand,n] at r
  by_cases k : u ∪ v ∈ l ∧ u \ v ∈ l
  · simp [demand,n,k] at r
  have eq : (u,v) = (c,s) := Option.some.inj (by simpa [demand,n,k] using r)
  cases eq
  refine ⟨denote_mem.mpr m.1,denote_mem.mpr m.2,?_,?_⟩
  · exact Classical.byContradiction (fun q => n ((nest_iff _ _).mpr (noncross q)))
  · rw [← clade_union,← clade_diff,denote_mem,denote_mem]
    exact k

def closeLoop {α : Type} [DecidableEq α] (cols : Sets α) : Nat → Sets α → Option (Sets α)
  | 0, _ => none
  | fuel+1, l =>
    if lamTest l then
      match missing l cols with
      | none => some l
      | some (c,s) => closeLoop cols fuel ((c \ s) :: (c ∪ s) :: l)
    else none

theorem denote_force {α : Type} [DecidableEq α] (l : Sets α) (c s : Finset α) :
    denote ((c \ s) :: (c ∪ s) :: l) = forceBoth (denote l) (clade c) (clade s) := by
  rw [denote_cons,denote_cons,clade_union,clade_diff]
  rfl

theorem close_loop_correct {α : Type} [DecidableEq α] [Fintype α] (cols : Sets α) {l : Sets α} (fuel : Nat)
    (enough : cap α < fuel + count (denote l)) :
    Trial (denote cols) (denote l) ((closeLoop cols fuel l).map denote) := by
  induction fuel generalizing l with
  | zero =>
    apply Trial.reject
    intro hl
    have le : count (denote l) ≤ cap α := count_le hl
    omega
  | succ fuel ih =>
    by_cases hl : lamTest l = true
    · cases q : missing l cols with
      | none =>
        simp only [closeLoop,hl,if_true,q,Option.map_some]
        exact Trial.accept ((lam_iff l).mp hl) (missing_none q)
      | some p =>
        rcases p with ⟨c,s⟩
        obtain ⟨hc,hs,x,neg⟩ := missing_some q
        have step := force_increases neg
        have ih' := ih (l := (c \ s) :: (c ∪ s) :: l) (by rw [denote_force]; omega)
        rw [denote_force] at ih'
        simp only [closeLoop,hl,if_true,q]
        exact Trial.force hc hs x neg ih'
    · simp only [closeLoop,if_neg hl,Option.map_none]
      exact Trial.reject (fun h => hl ((lam_iff l).mpr h))

def closeTest {α : Type} [DecidableEq α] [Fintype α] (cols l : Sets α) : Option (Sets α) :=
  closeLoop cols (cap α + 1) l

theorem close_correct {α : Type} [DecidableEq α] [Fintype α] (cols l : Sets α) :
    Trial (denote cols) (denote l) ((closeTest cols l).map denote) :=
  close_loop_correct cols (cap α + 1) (by omega)
end DolloClosure

namespace DolloClosure

def testPair {α : Type} [DecidableEq α] [Fintype α] (cols l : Sets α) (p : Finset α × Finset α) : Option (Sets α) :=
  if Disjoint p.1 p.2 ∧ p.1 ∪ p.2 ∉ l then
    closeTest cols ((p.1 ∪ p.2) :: l)
  else none

def tryPairs {α : Type} [DecidableEq α] [Fintype α] (cols l : Sets α) : Option (Sets α) :=
  scan (testPair cols l) (pairs l l)

theorem pairs_none {α : Type} [DecidableEq α] [Fintype α] {l cols : Sets α} (e : tryPairs cols l = none) :
    ∀ a b, pair (denote l) a b →
      Trial (denote cols) (add (denote l) (joinC a b)) none := by
  rintro _ _ ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,dis,n⟩
  have d : Disjoint a b := Finset.disjoint_left.mpr (fun _ h k => dis _ h k)
  have fresh : a ∪ b ∉ l := fun m => n (by rw [← clade_union]; exact denote_mem.mpr m)
  have t := scan_none e (a,b) (pair_mem.mpr ⟨ha,hb⟩)
  have fail : closeTest cols ((a ∪ b) :: l) = none := by
    simpa [testPair,d,fresh] using t
  have r := close_correct cols ((a ∪ b) :: l)
  rw [fail,denote_cons,clade_union] at r
  exact r

theorem pairs_some {α : Type} [DecidableEq α] [Fintype α] {l cols k : Sets α} (e : tryPairs cols l = some k) :
    ∃ a b, pair (denote l) a b ∧
      Trial (denote cols) (add (denote l) (joinC a b)) (some (denote k)) := by
  obtain ⟨⟨a,b⟩,mem,t⟩ := scan_some e
  have m := pair_mem.mp mem
  have good : Disjoint a b ∧ a ∪ b ∉ l := by
    by_contra no
    simp only [testPair,if_neg no] at t
    cases t
  have ok : closeTest cols ((a ∪ b) :: l) = some k := by
    simpa only [testPair,if_pos good] using t
  have r := close_correct cols ((a ∪ b) :: l)
  rw [ok,denote_cons,clade_union] at r
  refine ⟨clade a,clade b,⟨denote_mem.mpr m.1,denote_mem.mpr m.2,?_,?_⟩,r⟩
  · exact fun _ h k => Finset.disjoint_left.mp good.1 h k
  · rw [← clade_union,denote_mem]
    exact good.2

def solveLoop {α : Type} [DecidableEq α] [Fintype α] (cols : Sets α) : Nat → Sets α → Bool
  | 0, _ => false
  | fuel+1, l =>
    if fitsTest l cols then true
    else match tryPairs cols l with
         | none => false
         | some k => solveLoop cols fuel k

theorem solve_loop_correct {α : Type} [DecidableEq α] [Fintype α] (cols : Sets α) {l : Sets α} (fuel : Nat)
    (validL : valid (denote l) (denote cols)) (enough : cap α < fuel + count (denote l)) :
    Run (denote cols) (denote l) (solveLoop cols fuel l) := by
  induction fuel generalizing l with
  | zero =>
    have le : count (denote l) ≤ cap α := count_le validL.2.1
    omega
  | succ fuel ih =>
    by_cases fit : fitsTest l cols = true
    · simp only [solveLoop,if_pos fit]
      exact Run.done ((fits_iff _ _).mp fit)
    cases q : tryPairs cols l with
    | none =>
      simp only [solveLoop,if_neg fit,q]
      exact Run.blocked (fun h => fit ((fits_iff _ _).mpr h)) (pairs_none q)
    | some k =>
      simp only [solveLoop,if_neg fit,q]
      obtain ⟨a,b,ab,t⟩ := pairs_some q
      obtain ⟨kv,kh,ku⟩ := step_valid validL t
      have step := count_lt kh ku ab.2.2.2
      exact Run.commit ab t (ih kv (by omega))

def start {α : Type} [Fintype α] (xs : List α) : Sets α :=
  Finset.univ :: ∅ :: xs.map (fun x => {x})

theorem start_denotes {α : Type} [Fintype α] {xs : List α} (all : ∀ x, x ∈ xs) :
    denote (start xs) = base α := by
  have top : clade (Finset.univ : Finset α) = fullC := by
    funext x
    exact propext ⟨fun _ => True.intro,fun _ => Finset.mem_univ x⟩
  have bot : clade (∅ : Finset α) = emptyC := by
    funext x
    exact propext ⟨fun h => (Finset.notMem_empty x) h,fun h => False.elim h⟩
  have one (i : α) : clade ({i} : Finset α) = singletonC i :=
    funext (fun _ => propext Finset.mem_singleton)
  funext c
  apply propext
  constructor
  · rintro ⟨v,h,rfl⟩
    simp only [start,List.mem_cons,List.mem_map] at h
    rcases h with rfl | rfl | ⟨i,_,rfl⟩
    · exact Or.inl top
    · exact Or.inr (Or.inl bot)
    · exact Or.inr (Or.inr ⟨i,one i⟩)
  · rintro (rfl | rfl | ⟨i,rfl⟩)
    · exact ⟨_,List.mem_cons.mpr (Or.inl rfl),top.symm⟩
    · exact ⟨_,List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))),bot.symm⟩
    · exact ⟨{i},by simp [start,all i],(one i).symm⟩

def recognize {n : Nat} (cols : Sets (Fin n)) : Bool :=
  solveLoop cols (cap (Fin n) + 1) (start (List.finRange n))

theorem recognize_correct {n : Nat} (cols : Sets (Fin n)) :
    recognize cols = true ↔ feasible (denote cols) := by
  have st := start_denotes (xs := List.finRange n) (fun x => by simp)
  have v : valid (denote (start (List.finRange n))) (denote cols) := by
    rw [st]
    exact base_valid _
  exact run_correct (solve_loop_correct cols (cap (Fin n) + 1) v (by omega)) v
end DolloClosure

-- FromTree

namespace DolloClosure
open Bio.Dollo1

abbrev Vertex (N : Nat) := Fin (N+1)

/-- Reflexive ancestry. The parent slot of the root is ignored. -/
inductive Anc {N : Nat} (p : Vertex N → Vertex N) (a : Vertex N) : Vertex N → Prop where
  | here : Anc p a a
  | down {v : Vertex N} : v ≠ 0 → Anc p a (p v) → Anc p a v

theorem Anc.trans {N : Nat} {p : Vertex N → Vertex N} {x : Vertex N} {y : Vertex N} {z : Vertex N} (xy : Anc p x y) (yz : Anc p y z) : Anc p x z := by
  induction yz with
  | here => exact xy
  | down nz _ ih => exact .down nz ih

theorem Anc.le {N : Nat} {p : Vertex N → Vertex N} {x : Vertex N} {y : Vertex N} (hp : ∀ v, v ≠ 0 → p v < v) (h : Anc p x y) : x ≤ y := by
  induction h with
  | here => exact le_rfl
  | @down v nz _ ih => exact le_trans ih (le_of_lt (hp v nz))

theorem Anc.chain {N : Nat} {p : Vertex N → Vertex N} {x : Vertex N} {y : Vertex N} {z : Vertex N} (xz : Anc p x z) (yz : Anc p y z) : Anc p x y ∨ Anc p y x := by
  induction xz with
  | here => exact Or.inr yz
  | @down v nz xp ih =>
    cases yz with
    | here => exact Or.inl (.down nz xp)
    | down _ yp => exact ih yp

def gain {N : Nat} {n : Nat} (p : Vertex N → Vertex N) (f : Vertex N → Fin n → Bool)
    (j : Fin n) (v : Vertex N) : Prop :=
  v ≠ 0 ∧ f (p v) j = false ∧ f v j = true
def loss {N : Nat} {n : Nat} (p : Vertex N → Vertex N) (f : Vertex N → Fin n → Bool)
    (j : Fin n) (v : Vertex N) : Prop :=
  v ≠ 0 ∧ f (p v) j = true ∧ f v j = false

theorem from_gain {N : Nat} {n : Nat} {p : Vertex N → Vertex N} {f : Vertex N → Fin n → Bool} {r : List (List Bool)} (h : IsPhylogeny n r p f) {j : Fin n} {g v : Vertex N}
    (hg : gain p f j g) (onV : f v j = true) : Anc p g v := by
  have nz : v ≠ 0 := by
    intro eq
    rw [eq,h.2.1] at onV
    contradiction
  cases prev : f (p v) j with
  | false =>
    have eq : g = v := (h.2.2.1 j).unique hg ⟨nz,prev,onV⟩
    rw [eq]
    exact .here
  | true => exact .down nz (from_gain h hg prev)
termination_by v.val
decreasing_by exact h.1 v nz

theorem loss_below_gain {N : Nat} {n : Nat} {p : Vertex N → Vertex N} {f : Vertex N → Fin n → Bool} {r : List (List Bool)} (h : IsPhylogeny n r p f) {j : Fin n} {g b : Vertex N}
    (hg : gain p f j g) (hb : loss p f j b) : Anc p g b :=
  .down hb.1 (from_gain h hg hb.2.1)

theorem off_below_loss {N : Nat} {n : Nat} {p : Vertex N → Vertex N} {f : Vertex N → Fin n → Bool} {r : List (List Bool)} (h : IsPhylogeny n r p f) {j : Fin n} {v b : Vertex N}
    (hb : loss p f j b) (bv : Anc p b v) : f v j = false := by
  induction bv with
  | here => exact hb.2.2
  | @down w nz bw ih =>
    cases now : f w j with
    | false => rfl
    | true =>
      have gw : gain p f j w := ⟨nz,ih,now⟩
      have wb := loss_below_gain h gw hb
      have bad := le_trans (Anc.le h.1 wb) (Anc.le h.1 bw)
      exact False.elim ((not_le_of_gt (h.1 w nz)) bad)

theorem lost_if_off {N : Nat} {n : Nat} {p : Vertex N → Vertex N} {f : Vertex N → Fin n → Bool} {r : List (List Bool)} (_h : IsPhylogeny n r p f) {j : Fin n} {g v : Vertex N}
    (hg : gain p f j g) (gv : Anc p g v) (off : f v j = false) :
    ∃ b, loss p f j b ∧ Anc p b v := by
  induction gv with
  | here =>
    rw [hg.2.2] at off
    contradiction
  | @down w nz _ ih =>
    cases prev : f (p w) j with
    | false =>
      obtain ⟨b,hb,bp⟩ := ih prev
      exact ⟨b,hb,.down nz bp⟩
    | true => exact ⟨w,⟨nz,prev,off⟩,.here⟩

def desc {N : Nat} {α : Type} (p : Vertex N → Vertex N) (leaves : α → Vertex N) (v : Vertex N) :
    Cluster α := fun x => Anc p v (leaves x)

def treeFamily {N : Nat} {α : Type} (p : Vertex N → Vertex N) (leaves : α → Vertex N) :
    Family α := fun a => base α a ∨ ∃ v, a = desc p leaves v

theorem tree_laminar {N : Nat} {p : Vertex N → Vertex N} {α : Type} [Fintype α] (l : α → Vertex N) :
    laminar (treeFamily p l) := by
  intro a b ha hb
  apply noncross
  intro cr
  rcases ha with ba | ⟨x,rfl⟩
  · obtain ⟨⟨i,ai,bi⟩,⟨j,aj,nj⟩,⟨k,bk,nk⟩⟩ := cr
    rcases ba with rfl | rfl | ⟨z,rfl⟩
    · exact nk True.intro
    · exact ai
    · have ij : i=j := Eq.trans ai (Eq.symm aj)
      exact nj (ij ▸ bi)
  rcases hb with bb | ⟨y,rfl⟩
  · obtain ⟨⟨i,ai,bi⟩,⟨j,aj,nj⟩,⟨k,bk,nk⟩⟩ := cr
    rcases bb with rfl | rfl | ⟨z,rfl⟩
    · exact nj True.intro
    · exact bi
    · have ik : i=k := Eq.trans bi (Eq.symm bk)
      exact nk (ik ▸ ai)
  obtain ⟨⟨i,xi,yi⟩,⟨j,xj,nyj⟩,⟨k,yk,nxk⟩⟩ := cr
  rcases Anc.chain xi yi with xy | yx
  · exact nxk (Anc.trans xy yk)
  · exact nyj (Anc.trans yx xj)

theorem tree_display {N : Nat} {n : Nat} {p : Vertex N → Vertex N} {f : Vertex N → Fin n → Bool} {r : List (List Bool)} {α : Type} (h : IsPhylogeny n r p f) (l : α → Vertex N) (j : Fin n) :
    displays (treeFamily p l) (fun x => f (l x) j = true) := by
  classical
  obtain ⟨g,hg,_⟩ := h.2.2.1 j
  have gg : gain p f j g := hg
  by_cases lost : ∃ b, loss p f j b
  · obtain ⟨b,hb⟩ := lost
    refine ⟨desc p l g,desc p l b,Or.inr ⟨g,rfl⟩,Or.inr ⟨b,rfl⟩,
      fun _ u => Anc.trans (loss_below_gain h gg hb) u,?_⟩
    funext i
    apply propext
    constructor
    · intro onV
      exact ⟨from_gain h gg onV,fun off =>
        Bool.noConfusion (onV.symm.trans (off_below_loss h hb off))⟩
    · intro u
      cases e : f (l i) j with
      | true => rfl
      | false =>
        obtain ⟨d,hd,dl⟩ := lost_if_off h gg u.1 e
        have bd := h.2.2.2.1 j b d hb.1 hd.1 hb.2.1 hb.2.2 hd.2.1 hd.2.2
        subst d
        exact False.elim (u.2 dl)
  · refine ⟨desc p l g,emptyC,Or.inr ⟨g,rfl⟩,Or.inl (Or.inr (Or.inl rfl)),
      fun _ u => False.elim u,?_⟩
    funext i
    apply propext
    constructor
    · exact fun onV => ⟨from_gain h gg onV,fun h => h⟩
    · intro u
      cases e : f (l i) j with
      | true => rfl
      | false =>
        obtain ⟨b,hb,_⟩ := lost_if_off h gg u.1 e
        exact False.elim (lost ⟨b,hb⟩)

end DolloClosure

namespace DolloClosure
open Bio.Dollo1

def column (r : List (List Bool)) {n : Nat} (j : Fin n) : Finset (Fin r.length) :=
  Finset.univ.filter (fun i => (r.get i)[j.val]? = some true)

def columns (r : List (List Bool)) (n : Nat) : Sets (Fin r.length) :=
  (List.finRange n).map (column r)

theorem column_mem {n : Nat} (r : List (List Bool)) (j : Fin n) :
    column r j ∈ columns r n :=
  List.mem_map.mpr ⟨j,by simp,rfl⟩

theorem column_bit {n : Nat} (r : List (List Bool)) (i : Fin r.length) (j : Fin n) :
    clade (column r j) i ↔ (r.get i)[j.val]? = some true := by
  simp [clade,column]

theorem from_tree {N : Nat} {n : Nat} {p : Vertex N → Vertex N} {f : Vertex N → Fin n → Bool} {r : List (List Bool)} (h : IsPhylogeny n r p f) : feasible (denote (columns r n)) := by
  classical
  have hit (i : Fin r.length) : ∃ v, List.ofFn (f v) = r.get i := by
    obtain ⟨v,_,e⟩ := h.2.2.2.2.1 (r.get i) (List.get_mem r i)
    exact ⟨v,e⟩
  let l (i : Fin r.length) := Classical.choose (hit i)
  have lab (i : Fin r.length) : List.ofFn (f (l i)) = r.get i :=
    Classical.choose_spec (hit i)
  refine ⟨treeFamily p l,finite_all _,tree_laminar l,?_,?_⟩
  · exact ⟨Or.inl (Or.inl rfl),Or.inl (Or.inr (Or.inl rfl)),
      fun i => Or.inl (Or.inr (Or.inr ⟨i,rfl⟩))⟩
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
  have eq : clade (column r j) = (fun i => f (l i) j = true) := by
    funext i
    apply propext
    rw [column_bit,← lab i]
    simp [j.isLt]
  rw [eq]
  exact tree_display h l j

theorem tree_nonempty {N : Nat} {n : Nat} {p : Vertex N → Vertex N} {f : Vertex N → Fin n → Bool} {r : List (List Bool)} (h : IsPhylogeny n r p f) : r ≠ [] := by
  have leaf : IsLeaf p (Fin.last N) := by
    intro w nw eq
    have e := h.1 w nw
    rw [eq] at e
    exact (not_lt_of_ge (Fin.le_last w)) e
  have m := h.2.2.2.2.2 _ leaf
  intro eq
  rw [eq] at m
  cases m

end DolloClosure

-- Numbering

namespace DolloClosure
open Bio.Dollo1
open Classical

/-- Give a finite ranked tree contiguous increasing vertex numbers.
The second coordinate breaks ties between vertices of equal rank. -/
theorem numbering {ι : Type} [Fintype ι] (root : ι) (p : ι → ι) (rank : ι → Nat)
    (hp : ∀ x, x ≠ root → rank (p x) < rank x) :
    ∃ N : Nat, ∃ e : ι ≃ Vertex N, e root = 0 ∧ ∀ x, x ≠ root → e (p x) < e x := by
  let m := Fintype.card ι
  have pos : 0 < m := Fintype.card_pos_iff.mpr ⟨root⟩
  let idx := Fintype.equivFin ι
  let r (x : ι) := rank x * m + (idx x).val
  have mono {x y : ι} (h : rank x < rank y) : r x < r y := by
    have bound : (idx x).val < m := (idx x).isLt
    have t := Nat.mul_le_mul_right m h
    rw [Nat.succ_mul] at t
    unfold r
    omega
  have inj : Function.Injective r := by
    intro x y eq
    rcases lt_trichotomy (rank x) (rank y) with h|h|h
    · exact False.elim ((ne_of_lt (mono h)) eq)
    · unfold r at eq
      rw [h] at eq
      exact idx.injective (Fin.ext (Nat.add_left_cancel eq))
    · exact False.elim ((ne_of_lt (mono h)) eq.symm)
  let prior (x : ι) := Finset.univ.filter (fun y => r y < r x)
  have card (x : ι) : (prior x).card < m := by
    have ss : prior x ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _,?_⟩
      intro h
      exact (Nat.lt_irrefl (r x)) (Finset.mem_filter.mp (h (Finset.mem_univ x))).2
    exact (Finset.card_lt_card ss).trans_eq Finset.card_univ
  let N := m-1
  have count : m=N+1 := by unfold N; omega
  let f (x : ι) : Vertex N := ⟨(prior x).card,by rw [← count]; exact card x⟩
  have sorted {x y : ι} (h : r x < r y) : f x < f y := by
    apply Finset.card_lt_card (s := prior x) (t := prior y)
    constructor
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp hz).2 h⟩
    · intro hy
      have mem : x ∈ prior y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      exact Nat.lt_irrefl _ (Finset.mem_filter.mp (hy mem)).2
  have fi : Function.Injective f := by
    intro x y eq
    rcases lt_trichotomy (r x) (r y) with h|h|h
    · exact False.elim ((ne_of_lt (sorted h)) eq)
    · exact inj h
    · exact False.elim ((ne_of_lt (sorted h)) eq.symm)
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fi,by rw [Fintype.card_fin]; exact count⟩
  let e := Equiv.ofBijective f bij
  have earlier (x : ι) (nx : x ≠ root) : e (p x) < e x := sorted (mono (hp x nx))
  refine ⟨N,e,?_,earlier⟩
  obtain ⟨x,hx⟩ := e.surjective 0
  by_cases eq : x=root
  · exact eq ▸ hx
  · have bad := earlier x eq
    rw [hx] at bad
    exact False.elim ((not_lt_of_ge (Fin.zero_le _)) bad)

/-- Tree requirements before numbering. -/
def leafAt {ι : Type} (root : ι) (p : ι → ι) (v : ι) : Prop :=
  ∀ w, w ≠ root → p w ≠ v

structure TreeData (n : Nat) (rows : List (List Bool)) (ι : Type) where
  root : ι
  parent : ι → ι
  rank : ι → Nat
  lab : ι → Fin n → Bool
  earlier : ∀ v, v ≠ root → rank (parent v) < rank v
  zero : ∀ j, lab root j = false
  addOnce : ∀ j, ∃! v, v ≠ root ∧ lab (parent v) j = false ∧ lab v j = true
  dropOnce : ∀ j v w, v ≠ root → w ≠ root →
    lab (parent v) j = true → lab v j = false →
    lab (parent w) j = true → lab w j = false → v = w
  hasRow : ∀ r ∈ rows, ∃ v, leafAt root parent v ∧ List.ofFn (lab v) = r
  onlyRows : ∀ v, leafAt root parent v → List.ofFn (lab v) ∈ rows

theorem TreeData.realize {ι : Type} [Fintype ι] {n : Nat} {rows : List (List Bool)} (t : TreeData n rows ι) (lengths : ∀ r ∈ rows, r.length = n) :
    OneDollo rows := by
  obtain ⟨N,e,zero,lt⟩ := numbering t.root t.parent t.rank t.earlier
  let p (v : Vertex N) := e (t.parent (e.symm v))
  let f (v : Vertex N) := t.lab (e.symm v)
  have nz (x : Vertex N) : x ≠ 0 ↔ e.symm x ≠ t.root := by
    constructor
    · intro h eq
      exact h ((e.apply_symm_apply x).symm.trans ((congrArg e eq).trans zero))
    · intro h eq
      exact h (e.injective ((e.apply_symm_apply x).trans (eq.trans zero.symm)))
  have pe (x : ι) : p (e x) = e (t.parent x) := by simp [p]
  have fe (x : ι) : f (e x) = t.lab x := by simp [f]
  have fp (v : Vertex N) : f (p v) = t.lab (t.parent (e.symm v)) := fe _
  have leaves (x : ι) : IsLeaf p (e x) ↔ leafAt t.root t.parent x := by
    constructor
    · intro h y ny eq
      have z : e y ≠ 0 := (nz _).mpr (by simpa using ny)
      exact h _ z (by rw [pe,eq])
    · intro h w nw eq
      exact h _ ((nz _).mp nw) (e.injective eq)
  refine ⟨n,lengths,N,p,f,?_,?_,?_,?_,?_,?_⟩
  · intro v nv
    have h := lt (e.symm v) ((nz _).mp nv)
    rw [e.apply_symm_apply] at h
    exact h
  · intro j
    rw [← zero,fe]
    exact t.zero j
  · intro j
    obtain ⟨x,⟨nx,bx,ax⟩,uniq⟩ := t.addOnce j
    refine ⟨e x,⟨(nz _).mpr (by simpa using nx),?_,?_⟩,?_⟩
    · rw [pe,fe]; exact bx
    · rw [fe]; exact ax
    · rintro v ⟨nv,bv,av⟩
      rw [fp] at bv
      have h := uniq (e.symm v) ⟨(nz _).mp nv,bv,av⟩
      exact (e.apply_symm_apply v).symm.trans (congrArg e h)
  · intro j v w nv nw bv av bw aw
    rw [fp] at bv bw
    exact e.symm.injective (t.dropOnce j (e.symm v) (e.symm w)
      ((nz _).mp nv) ((nz _).mp nw) bv av bw aw)
  · intro r m
    obtain ⟨x,hx,eq⟩ := t.hasRow r m
    exact ⟨e x,(leaves x).mpr hx,by rw [fe]; exact eq⟩
  · intro v hv
    obtain ⟨x,rfl⟩ := e.surjective v
    rw [fe]
    exact t.onlyRows _ ((leaves x).mp hv)
end DolloClosure

-- BuildTree

namespace DolloClosure
open Classical

abbrev Branch {α : Type} (H : Family α) := {a // H a ∧ ∃ i, a i}
abbrev Node {α : Type} (H : Family α) := Option (Option (Branch H))

def root {α : Type} (H : Family α) : Node H := none
def stem {α : Type} (H : Family α) : Node H := some none
def node {α : Type} {H : Family α} (c : Branch H) : Node H := some (some c)

def immediate {α : Type} {H : Family α} (c d : Branch H) : Prop :=
  strict c.val d.val ∧ ∀ ⦃a⦄, H a → strict c.val a → sub d.val a

theorem parent_exists {α : Type} {H : Family α} (hf : finiteFamily H) (hl : laminar H) (ha : anchors H)
    (c : Branch H) (nt : c.val ≠ fullC) : ∃ d, immediate c d := by
  obtain ⟨l,mem⟩ := hf
  have ct : strict c.val fullC := ⟨fun _ _ => True.intro,
    fun e => nt (sub_equal (fun _ _ => True.intro) e)⟩
  obtain ⟨d,⟨hd,cd⟩,_,sm⟩ := minimal_aux strict (fun _ _ _ => strict.trans)
    strict_irrefl (fun d => H d ∧ strict c.val d) l (x := fullC) ⟨ha.1,ct⟩
  obtain ⟨i,ci⟩ := c.property.2
  refine ⟨⟨d,hd,i,cd.1 i ci⟩,cd,?_⟩
  intro a aa ca
  rcases hl hd aa with da|ad|dis
  · exact da
  · exact Classical.byContradiction (fun nda =>
      sm a (mem aa) ⟨aa,ca⟩ ⟨ad,nda⟩)
  · exact False.elim (dis i (cd.1 i ci) (ca.1 i ci))

noncomputable def up {α : Type} {H : Family α} (hf : finiteFamily H) (hl : laminar H) (ha : anchors H)
    (c : Branch H) (nt : c.val ≠ fullC) : Branch H :=
  Classical.choose (parent_exists hf hl ha c nt)

theorem up_spec {α : Type} {H : Family α} (hf : finiteFamily H) (hl : laminar H) (ha : anchors H) (c : Branch H) (nt : c.val ≠ fullC) :
    immediate c (up hf hl ha c nt) :=
  Classical.choose_spec (parent_exists hf hl ha c nt)

noncomputable def parent {α : Type} {H : Family α} (hf : finiteFamily H) (hl : laminar H) (ha : anchors H) :
    Node H → Node H
  | none => none
  | some none => none
  | some (some c) => if nt : c.val = fullC then stem H else node (up hf hl ha c nt)

theorem above_parent {α : Type} {H : Family α} (hf : finiteFamily H) (hl : laminar H) (ha : anchors H) {c : Branch H} {a : Cluster α} (aa : H a) (ca : strict c.val a) :
    ∃ d, parent hf hl ha (node c) = node d ∧ immediate c d ∧ sub d.val a := by
  have nt : c.val ≠ fullC := fun e => ca.2 (fun _ _ => by rw [e]; trivial)
  have spec := up_spec hf hl ha c nt
  exact ⟨_,by simp [parent,node,nt],spec,spec.2 aa ca⟩

theorem parent_actual {α : Type} {H : Family α} (hf : finiteFamily H) (hl : laminar H) (ha : anchors H) {c d : Branch H} (h : parent hf hl ha (node c) = node d) :
    immediate c d := by
  by_cases top : c.val = fullC
  · simp [parent,node,stem,top] at h
  · have e : up hf hl ha c top = d := by simpa [parent,node,top] using h
    exact e ▸ up_spec hf hl ha c top

theorem parent_stem {α : Type} {H : Family α} (hf : finiteFamily H) (hl : laminar H) (ha : anchors H) {c : Branch H} :
    parent hf hl ha (node c) = stem H ↔ c.val = fullC := by
  by_cases top : c.val = fullC <;> simp [parent,node,stem,top]

noncomputable def leavesIn {α : Type} [Fintype α] (a : Cluster α) : Finset α := Finset.univ.filter a

noncomputable def level {α : Type} {H : Family α} [Fintype α] : Node H → Nat
  | none => 0
  | some none => 1
  | some (some c) => Fintype.card α + 2 - (leavesIn c.val).card

theorem earlier {α : Type} {H : Family α} (hf : finiteFamily H) (hl : laminar H) (ha : anchors H) [Fintype α] (v : Node H) (nv : v ≠ root H) :
    level (parent hf hl ha v) < level v := by
  rcases v with _|(_|c)
  · exact False.elim (nv rfl)
  · exact Nat.zero_lt_one
  have le := Finset.card_le_univ (leavesIn c.val)
  by_cases top : c.val = fullC
  · rw [show parent hf hl ha (some (some c)) = stem H from
      (parent_stem hf hl ha).mpr top]
    simp only [level,stem]
    omega
  let d := up hf hl ha c top
  have dc : strict c.val d.val := (up_spec hf hl ha c top).1
  have ss : leavesIn c.val ⊂ leavesIn d.val := by
    refine ⟨fun x h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,dc.1 x
      (Finset.mem_filter.mp h).2⟩,?_⟩
    intro e
    exact dc.2 (fun x dx => (Finset.mem_filter.mp
      (e (Finset.mem_filter.mpr ⟨Finset.mem_univ x,dx⟩))).2)
  have lt := Finset.card_lt_card ss
  have e : parent hf hl ha (some (some c)) = node d := by simp [parent,top,d]
  rw [e]
  simp only [level,node]
  omega

def tip {α : Type} {H : Family α} (ha : anchors H) (i : α) : Branch H := ⟨singletonC i,ha.2.2 i,i,rfl⟩
def whole {α : Type} {H : Family α} (ha : anchors H) (i : α) : Branch H := ⟨fullC,ha.1,i,True.intro⟩

theorem tip_leaf {α : Type} {H : Family α} (hf : finiteFamily H) (hl : laminar H) (ha : anchors H) (i : α) : leafAt (root H) (parent hf hl ha) (node (tip ha i)) := by
  intro w nw e
  rcases w with _|(_|c)
  · exact nw rfl
  · cases e
  have h := (parent_actual hf hl ha (c := c) (d := tip ha i) e).1
  obtain ⟨x,cx⟩ := c.property.2
  have xi : x = i := h.1 x cx
  apply h.2
  intro y hy
  have yi : y = i := hy
  exact (xi.trans yi.symm) ▸ cx

theorem leaf_tip {α : Type} {H : Family α} (hf : finiteFamily H) (hl : laminar H) (ha : anchors H) (i : α) (v : Node H) (lv : leafAt (root H) (parent hf hl ha) v) :
    ∃ j, v = node (tip ha j) := by
  rcases v with _|(_|c)
  · exact False.elim (lv (stem H) (by simp [stem,root]) rfl)
  · exact False.elim (lv (node (whole ha i)) (by simp [node,root])
      ((parent_stem hf hl ha).mpr rfl))
  obtain ⟨x,cx⟩ := c.property.2
  have sc : sub (singletonC x) c.val := by
    intro y hy
    change y=x at hy
    exact hy.symm ▸ cx
  by_cases small : sub c.val (singletonC x)
  · have eq : c = tip ha x := Subtype.ext (sub_equal small sc)
    exact ⟨x,congrArg node eq⟩
  have hfCopy := hf
  obtain ⟨l,mem⟩ := hfCopy
  obtain ⟨a,⟨aa,ac,ax⟩,_,mx⟩ :=
    minimal_aux (fun (a b : Cluster α) => strict b a)
      (fun _ _ _ u v => strict.trans v u) strict_irrefl
      (fun z => H z ∧ strict z c.val ∧ z x) l (x := singletonC x)
      ⟨ha.2.2 x,⟨sc,small⟩,rfl⟩
  let b : Branch H := ⟨a,aa,x,ax⟩
  obtain ⟨d,pd,bd,dc⟩ := above_parent hf hl ha (c := b) c.property.1 ac
  have cd : sub c.val d.val := Classical.byContradiction (fun ncd =>
    mx d.val (mem d.property.1) ⟨d.property.1,⟨dc,ncd⟩,bd.1.1 x ax⟩ bd.1)
  have eq : d = c := Subtype.ext (sub_equal dc cd)
  exact False.elim (lv (node b) (by simp [node,root]) (pd.trans (congrArg node eq)))

end DolloClosure

-- Characters

namespace DolloClosure
open Classical

def traitOK {α : Type} {H : Family α} (hf : finiteFamily H) (hl : laminar H) (ha : anchors H)
    (s : Cluster α) (f : Node H → Bool) : Prop :=
  f (root H) = false ∧
  (∃! v, v ≠ root H ∧ f (parent hf hl ha v) = false ∧ f v = true) ∧
  (∀ v w, v ≠ root H → w ≠ root H →
    f (parent hf hl ha v) = true → f v = false →
    f (parent hf hl ha w) = true → f w = false → v = w) ∧
  ∀ i, f (node (tip ha i)) = true ↔ s i

/-- Empty support gains on the stem and loses before the top clade. -/
def blank {α : Type} {H : Family α} : Node H → Bool
  | some none => true
  | _ => false

noncomputable def signal {α : Type} {H : Family α} (g b : Cluster α) : Node H → Bool
  | some (some c) => decide (sub c.val g ∧ ¬ sub c.val b)
  | _ => false

theorem blank_ok {α : Type} {H : Family α} (hf : finiteFamily H) (hl : laminar H) (ha : anchors H) : traitOK hf hl ha emptyC blank := by
  refine ⟨rfl,⟨stem H,⟨by simp [stem,root],rfl,rfl⟩,?_⟩,?_,?_⟩
  · rintro (_|(_|c)) h
    · cases h.2.2
    · rfl
    · cases h.2.2
  · have all (v : Node H) (h : blank (parent hf hl ha v) = true) :
        ∃ c, v = node c ∧ c.val = fullC := by
      rcases v with _|(_|c)
      · cases h
      · cases h
      by_cases t : c.val = fullC
      · exact ⟨c,rfl,t⟩
      · simp [parent,t,node,blank] at h
    intro v w _ _ a _ d _
    obtain ⟨c,rfl,e⟩ := all v a
    obtain ⟨z,rfl,u⟩ := all w d
    exact congrArg node (Subtype.ext (e.trans u.symm))
  · intro i
    exact ⟨fun h => Bool.noConfusion h,fun h => False.elim h⟩

theorem lit {α : Type} {H : Family α} {g : Cluster α} {b : Cluster α} (c : Branch H) :
    signal g b (node c) = true ↔ sub c.val g ∧ ¬ sub c.val b := by
  simp [signal,node]

theorem parent_unlit {α : Type} {H : Family α} {g : Cluster α} {b : Cluster α} (hf : finiteFamily H) (hl : laminar H) (ha : anchors H) (c : Branch H) (e : c.val = g) :
    signal g b (parent hf hl ha (node c)) = false := by
  by_cases t : c.val = fullC
  · rw [(parent_stem hf hl ha).mpr t]
    rfl
  · have no : ¬ sub (up hf hl ha c t).val g := by
      rw [← e]
      exact (up_spec hf hl ha c t).1.2
    simp [parent,node,t,signal,no]

theorem only_gain {α : Type} {H : Family α} {g : Cluster α} {b : Cluster α} (hf : finiteFamily H) (hl : laminar H) (ha : anchors H) (hg : H g) (c : Branch H)
    (prev : signal g b (parent hf hl ha (node c)) = false)
    (now : signal g b (node c) = true) : c.val = g := by
  have litC := (lit c).mp now
  by_cases gc : sub g c.val
  · exact sub_equal litC.1 gc
  obtain ⟨d,pd,cd,dg⟩ := above_parent hf hl ha hg (show strict c.val g from ⟨litC.1,gc⟩)
  have flash : signal g b (node d) = true :=
    (lit d).mpr ⟨dg,fun db => litC.2 (cd.1.1.trans db)⟩
  rw [pd,flash] at prev
  contradiction

theorem only_loss {α : Type} {H : Family α} {g : Cluster α} {b : Cluster α} (hf : finiteFamily H) (hl : laminar H) (ha : anchors H) (hb : H b) (v : Node H)
    (prev : signal g b (parent hf hl ha v) = true)
    (now : signal g b v = false) : ∃ c, v = node c ∧ c.val = b := by
  rcases v with _|(_|c)
  · cases prev
  · cases prev
  by_cases top : c.val = fullC
  · simp [parent,top,stem,signal] at prev
  let d := up hf hl ha c top
  have pd : parent hf hl ha (node c) = node d := by simp [parent,node,d,top]
  change signal g b (parent hf hl ha (node c)) = true at prev
  rw [pd] at prev
  have dOn := (lit d).mp prev
  have cd : immediate c d := up_spec hf hl ha c top
  have cg : sub c.val g := cd.1.1.trans dOn.1
  have cb : sub c.val b := by
    apply Classical.byContradiction
    intro ncb
    have e : signal g b (node c) = true := (lit c).mpr ⟨cg,ncb⟩
    exact Bool.noConfusion (now.symm.trans e)
  have bc : sub b c.val := Classical.byContradiction
    (fun bad => dOn.2 (cd.2 hb ⟨cb,bad⟩))
  exact ⟨c,rfl,sub_equal cb bc⟩

theorem signal_ok {α : Type} {H : Family α} {g : Cluster α} {b : Cluster α} (hf : finiteFamily H) (hl : laminar H) (ha : anchors H) (hg : H g) (hb : H b) (x : α) (gx : g x) (nbx : ¬ b x) :
    traitOK hf hl ha (minus g b) (signal g b) := by
  let G : Branch H := ⟨g,hg,x,gx⟩
  refine ⟨rfl,⟨node G,⟨by simp [node,root],parent_unlit hf hl ha G rfl,?_⟩,?_⟩,?_,?_⟩
  · exact (lit G).mpr ⟨fun _ h => h,fun gb => nbx (gb x gx)⟩
  · rintro (_|(_|c)) h
    · cases h.2.2
    · cases h.2.2
    · exact congrArg node (Subtype.ext (only_gain hf hl ha hg c h.2.1 h.2.2))
  · intro v w _ _ a a' d d'
    obtain ⟨c,rfl,cb⟩ := only_loss hf hl ha hb v a a'
    obtain ⟨z,rfl,zb⟩ := only_loss hf hl ha hb w d d'
    exact congrArg node (Subtype.ext (cb.trans zb.symm))
  · intro i
    rw [lit]
    have one (z : Cluster α) : sub (tip ha i).val z ↔ z i := by
      constructor
      · exact fun h => h i rfl
      · intro zi j hj
        change j=i at hj
        exact hj.symm ▸ zi
    rw [one,one]
    rfl

theorem character {α : Type} {H : Family α} {s : Cluster α} (hf : finiteFamily H) (hl : laminar H) (ha : anchors H) (h : displays H s) :
    ∃ f, traitOK hf hl ha s f := by
  rcases h with ⟨g,b,hg,hb,_,rfl⟩
  by_cases nonempty : ∃ i, minus g b i
  · obtain ⟨i,gi,nb⟩ := nonempty
    exact ⟨_,signal_ok hf hl ha hg hb i gi nb⟩
  have e : minus g b = emptyC :=
    sub_equal (fun i hi => False.elim (nonempty ⟨i,hi⟩)) (fun _ h => False.elim h)
  rw [e]
  exact ⟨blank,blank_ok hf hl ha⟩

end DolloClosure

-- Matrix

namespace DolloClosure
open Bio.Dollo1
open Classical

theorem row_eq {n : Nat} {rows : List (List Bool)} {i : Fin rows.length} {f : Fin n → Bool} (len : (rows.get i).length = n)
    (h : ∀ j, f j = true ↔ clade (column rows j) i) :
    List.ofFn f = rows.get i := by
  apply List.ext_getElem (by simp only [List.length_ofFn,len])
  intro k hk kr
  have lt : k < n := by simpa only [len] using kr
  have e := h ⟨k,lt⟩
  rw [column_bit] at e
  simp only [List.getElem?_eq_getElem kr,Option.some.injEq] at e
  rw [List.getElem_ofFn]
  exact Bool.eq_iff_iff.mpr e

theorem to_tree {n : Nat} {rows : List (List Bool)} (hne : rows ≠ []) (len : ∀ r ∈ rows, r.length = n)
    (yes : feasible (denote (columns rows n))) : OneDollo rows := by
  obtain ⟨H,hf,hl,ha,fit⟩ := yes
  have get (j : Fin n) := character hf hl ha (fit (denote_mem.mpr (column_mem rows j)))
  let f (v : Node H) (j : Fin n) := Classical.choose (get j) v
  have ok (j : Fin n) : traitOK hf hl ha (clade (column rows j)) (fun v => f v j) :=
    Classical.choose_spec (get j)
  have eq (i : Fin rows.length) : List.ofFn (f (node (tip ha i))) = rows.get i :=
    row_eq (len _ (List.get_mem _ i)) (fun j => (ok j).2.2.2 i)
  let i₀ : Fin rows.length := ⟨0,List.length_pos_of_ne_nil hne⟩
  have has (r : List Bool) (m : r ∈ rows) :
      ∃ v, leafAt (root H) (parent hf hl ha) v ∧ List.ofFn (f v) = r := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp m
    exact ⟨_,tip_leaf hf hl ha i,(eq i).trans hi⟩
  have only (v : Node H) (lv : leafAt (root H) (parent hf hl ha) v) :
      List.ofFn (f v) ∈ rows := by
    obtain ⟨i,rfl⟩ := leaf_tip hf hl ha i₀ v lv
    rw [eq]
    exact List.get_mem _ i
  let t : TreeData n rows (Node H) :=
    ⟨root H,parent hf hl ha,level,f,earlier hf hl ha,fun j => (ok j).1,
      fun j => (ok j).2.1,fun j => (ok j).2.2.1,has,only⟩
  exact t.realize len

/-- Accept precisely the nonempty rectangular matrices with a display. -/
def decideDollo : List (List Bool) → Bool
  | [] => false
  | r :: rs =>
    if (r :: rs).all (fun x => decide (x.length = r.length)) then
      recognize (columns (r :: rs) r.length)
    else false

theorem decideDollo_correct (rows : List (List Bool)) :
    OneDollo rows ↔ decideDollo rows = true := by
  cases rows with
  | nil =>
    constructor
    · rintro ⟨_,_,_,_,_,h⟩
      exact False.elim (tree_nonempty h rfl)
    · intro h
      cases h
  | cons r rs =>
    have eq : decideDollo (r::rs) = true ↔
        (∀ x ∈ r::rs, x.length = r.length) ∧
        feasible (denote (columns (r::rs) r.length)) := by
      simp [decideDollo,List.all_eq_true,recognize_correct]
    rw [eq]
    constructor
    · rintro ⟨m,lens,N,p,f,h⟩
      have e : r.length = m := lens _ (by simp)
      subst m
      exact ⟨lens,from_tree h⟩
    · rintro ⟨lens,h⟩
      exact to_tree (by simp) lens h

end DolloClosure

-- StackCode

/- A finite-alphabet stack language. The separate Boolean output stack is
touched only at termination. The working stacks carry Option Bool symbols. -/
namespace DolloMachine

open Function Turing

abbrev Token := Option Bool
abbrev Word := List Token
abbrev Reg := Fin 7
abbrev Store := Reg → Word
abbrev Tape := Option Reg
abbrev Scratch := Option Token

abbrev alphabet : Tape → Type
  | none => Bool
  | some _ => Token

def tapes (s : Store) : (k : Tape) → List (alphabet k)
  | none => []
  | some i => s i

theorem tapes_set (s : Store) (k : Reg) (w : Word) :
    update (tapes s) (some k) w = tapes (update s k w) := by
  funext t
  cases t with
  | none => exact update_of_ne (show (none : Tape) ≠ some k by simp) w (tapes s)
  | some i =>
    by_cases eq : i=k
    · subst i
      rw [update_self]
      exact (update_self k w s).symm
    · exact (update_of_ne (show some i ≠ some k by simpa using eq) w (tapes s)).trans
        (update_of_ne eq w s).symm

inductive Action where
  | discard (r : Reg)
  | push (r : Reg) (c : Token)
  | readPush (r d : Reg) (f : Option Token → Token)

structure Test where
  r : Reg
  f : Option Token → Bool

def Test.run (t : Test) (s : Store) := t.f (s t.r).head?

def Action.run (s : Store) : Action → Store
  | .discard k => update s k (s k).tail
  | .push k c => update s k (c :: s k)
  | .readPush i k f => update s k (f (s i).head? :: s k)

inductive Code where
  | atom (a : Action)
  | seq (p q : Code)
  | cond (t : Test) (p q : Code)
  | loop (t : Test) (p : Code)

/-- The cost counts calls to TM2.step, including each guard evaluation. -/
inductive Exec : Code → Store → Store → Nat → Prop where
  | atom (a : Action) (s : Store) : Exec (.atom a) s (a.run s) 1
  | seq {a b x y z m n} : Exec a x y m → Exec b y z n → Exec (.seq a b) x z (m+n)
  | yes {t : Test} {a b x y n} :
      t.run x = true → Exec a x y n → Exec (.cond t a b) x y (1+n)
  | no {t : Test} {a b x y n} :
      t.run x = false → Exec b x y n → Exec (.cond t a b) x y (1+n)
  | stop {t : Test} {a x} : t.run x = false → Exec (.loop t a) x x 1
  | more {t : Test} {a x y z m n} : t.run x = true →
      Exec a x y m → Exec (.loop t a) y z n → Exec (.loop t a) x z (1+m+n)

abbrev Instr (L : Type) := TM2.Stmt alphabet L Scratch
abbrev Config (L : Type) := TM2.Cfg alphabet L Scratch

def clean {L : Type} (k : L) : Instr L :=
  .load (fun _ => none) (.goto (fun _ => k))

def issue {L : Type} (a : Action) (k : L) : Instr L :=
  match a with
  | .discard i => .pop (some i) (fun _ _ => none) (clean k)
  | .push i c => .push (some i) (fun _ => c) (clean k)
  | .readPush i d f => .peek (some i) (fun _ h => h) (.push (some d) f (clean k))

def check {L : Type} (t : Test) (yes no : L) : Instr L :=
  .peek (some t.r) (fun _ h => h) (.branch t.f (clean yes) (clean no))

def atLabel {L : Type} (k : L) (s : Store) : Config L := ⟨some k,none,tapes s⟩

theorem issue_step {L : Type} (k : L) (a : Action) (s : Store) :
    TM2.stepAux (issue a k) none (tapes s) = atLabel k (a.run s) := by
  cases a <;> simp [issue,clean,atLabel,Action.run,tapes_set,tapes,TM2.stepAux]

theorem check_step {L : Type} (t : Test) (s : Store) (yes no : L) :
    TM2.stepAux (check t yes no) none (tapes s) =
      atLabel (if t.run s then yes else no) s := by
  have p : tapes s (some t.r) = s t.r := rfl
  simp only [check,TM2.stepAux,p,Test.run]
  by_cases e : t.f (s t.r).head? = true
  · simp [e,clean,atLabel,TM2.stepAux]
  · simp [Bool.eq_false_iff.mpr e,clean,atLabel,TM2.stepAux]

def Code.Label : Code → Type
  | .atom _ => Unit
  | .seq a b => Sum a.Label b.Label
  | .cond _ a b => Option (Sum a.Label b.Label)
  | .loop _ a => Option a.Label

abbrev Code.finite : (p : Code) → Fintype p.Label
  | .atom _ => inferInstanceAs (Fintype Unit)
  | .seq a b =>
    letI := a.finite
    letI := b.finite
    inferInstanceAs (Fintype (Sum a.Label b.Label))
  | .cond _ a b =>
    letI := a.finite
    letI := b.finite
    inferInstanceAs (Fintype (Option (Sum a.Label b.Label)))
  | .loop _ a =>
    letI := a.finite
    inferInstanceAs (Fintype (Option a.Label))

def Code.entry : (p : Code) → p.Label
  | .atom _ => ()
  | .seq a _ => Sum.inl a.entry
  | .cond _ _ _ => none
  | .loop _ _ => none

/-- Compile to any enclosing label space, with a specified continuation. -/
def emit {L : Type} : (p : Code) → (p.Label → L) → L → p.Label → Instr L
  | .atom a, _, k, _ => issue a k
  | .seq a b, tag, k, i =>
    Sum.elim (emit a (fun j => tag (.inl j)) (tag (.inr b.entry)))
      (emit b (fun j => tag (.inr j)) k) i
  | .cond t a b, tag, k, i =>
    match (show Option (Sum a.Label b.Label) from i) with
    | none => check t (tag (some (.inl a.entry))) (tag (some (.inr b.entry)))
    | some (.inl j) => emit a (fun x => tag (some (.inl x))) k j
    | some (.inr j) => emit b (fun x => tag (some (.inr x))) k j
  | .loop t a, tag, k, i =>
    match (show Option a.Label from i) with
    | none => check t (tag (some a.entry)) k
    | some j => emit a (fun x => tag (some x)) (tag none) j

def trace {L : Type} (m : L → Instr L) (i : L) (x : Store) (j : L) (y : Store) (n : Nat) : Prop :=
  (flip bind (TM2.step m))^[n] (some (atLabel i x)) = some (atLabel j y)

theorem trace.trans {L : Type} {m : L → Instr L} {i j k : L} {x y z : Store} {s t : Nat}
    (h : trace m i x j y s) (q : trace m j y k z t) : trace m i x k z (s+t) := by
  unfold trace at *
  rw [Nat.add_comm,Function.iterate_add_apply,h,q]

theorem trace.action {L : Type} {m : L → Instr L} {i k : L} {a : Action} (s : Store)
    (e : m i = issue a k) : trace m i s k (a.run s) 1 := by
  change some (TM2.stepAux (m i) none (tapes s)) = _
  rw [e,issue_step]

theorem trace.guard {L : Type} {m : L → Instr L} {i j k : L} {t : Test} (s : Store)
    (e : m i = check t j k) : trace m i s (if t.run s then j else k) s 1 := by
  change some (TM2.stepAux (m i) none (tapes s)) = _
  rw [e,check_step]

end DolloMachine

namespace DolloMachine
open Function Turing

theorem simulate {L : Type} {p : Code} {x : Store} {y : Store} {n : Nat} (h : Exec p x y n) (m : L → Instr L) (tag : p.Label → L)
    (k : L) (ok : ∀ i, m (tag i) = emit p tag k i) :
    trace m (tag p.entry) x k y n := by
  induction h generalizing k with
  | atom a s =>
    exact trace.action s (ok ())
  | @seq a b x y z m₁ m₂ _ _ ih₁ ih₂ =>
    let left : a.Label → L := fun i => tag (Sum.inl i)
    let right : b.Label → L := fun i => tag (Sum.inr i)
    have first := ih₁ left (right b.entry) (fun i => ok (Sum.inl i))
    have second := ih₂ right k (fun i => ok (Sum.inr i))
    exact first.trans second
  | @yes t a b x y n e _ ih =>
    let left : a.Label → L := fun i => tag (some (Sum.inl i))
    let right : b.Label → L := fun i => tag (some (Sum.inr i))
    have entry : m (tag none) = check t (left a.entry) (right b.entry) := ok none
    have branchStep := trace.guard x entry
    rw [if_pos e] at branchStep
    exact branchStep.trans (ih left k (fun i => ok (some (Sum.inl i))))
  | @no t a b x y n e _ ih =>
    let left : a.Label → L := fun i => tag (some (Sum.inl i))
    let right : b.Label → L := fun i => tag (some (Sum.inr i))
    have entry : m (tag none) = check t (left a.entry) (right b.entry) := ok none
    have branchStep := trace.guard x entry
    rw [if_neg (by rw [e]; decide)] at branchStep
    exact branchStep.trans (ih right k (fun i => ok (some (Sum.inr i))))
  | @stop t a x e =>
    have entry : m (tag none) = check t (tag (some a.entry)) k := ok none
    have branchStep := trace.guard x entry
    rw [if_neg (by rw [e]; decide)] at branchStep
    exact branchStep
  | @more t a x y z m₁ m₂ e _ _ ih₁ ih₂ =>
    let body : a.Label → L := fun i => tag (some i)
    have entry : m (tag none) = check t (body a.entry) k := ok none
    have branchStep := trace.guard x entry
    rw [if_pos e] at branchStep
    have runBody := ih₁ body (tag none) (fun i => ok (some i))
    exact (branchStep.trans runBody).trans (ih₂ tag k ok)

/-- Register zero is the main stack. At the end it must contain a single
Boolean token. All other working stacks must have been cleared. -/
def ready (w : Word) : Store := fun i => if i=0 then w else []

def finish {L : Type} : Instr L :=
  .pop (some 0) (fun _ v => v)
    (.push none (fun t => t.join.getD false) (.load (fun _ => none) .halt))

def program (p : Code) : Option p.Label → Instr (Option p.Label)
  | none => finish
  | some i => emit p some none i

noncomputable abbrev machine (p : Code) : FinTM2 where
  K := Tape
  k₀ := some 0
  k₁ := none
  Γ := alphabet
  Λ := Option p.Label
  main := some p.entry
  σ := Scratch
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Token)
  ΛFin := by letI := p.finite; infer_instance
  m := program p

theorem start_eq (p : Code) (w : Word) :
    initList (machine p) w = atLabel (some p.entry) (ready w) := by
  unfold initList atLabel
  congr 1
  funext i
  cases i with
  | none => simp [machine,tapes]
  | some i =>
    by_cases eq : i=0
    · subst i; simp [machine,tapes,ready]
    · simp [machine,tapes,ready,eq]

theorem finish_eq (p : Code) (b : Bool) :
    (machine p).step (atLabel (none : Option p.Label) (ready [some b])) =
      some (haltList (machine p) [b]) := by
  change some (TM2.stepAux finish none (tapes (ready [some b]))) = _
  simp only [finish,TM2.stepAux]
  unfold haltList
  congr 2
  funext i
  cases i with
  | none => simp [machine,tapes,ready]
  | some i =>
    by_cases eq : i=0
    · subst i; simp [machine,tapes,ready]
    · simp [machine,tapes,ready,eq]

theorem output_eq {p : Code} {n : Nat} {w : Word} {b : Bool}
    (h : Exec p (ready w) (ready [some b]) n) :
    (flip bind (machine p).step)^[n+1] (some (initList (machine p) w)) =
      some (haltList (machine p) [b]) := by
  have sim := simulate h (program p) some none (fun _ => rfl)
  unfold trace at sim
  rw [Function.iterate_succ_apply',start_eq]
  change (flip bind (machine p).step)
    ((flip bind (TM2.step (program p)))^[n] (some (atLabel (some p.entry) (ready w)))) = _
  rw [sim]
  exact finish_eq p b

/-- General transfer to the exact Mathlib computability predicate used by
the proposed statement, including the final output instruction. -/
noncomputable def certified {A : Type} {input : A → Word} {f : A → Bool}
    (p : Code) (time : Polynomial Nat)
    (runs : ∀ a, ∃ t, Exec p (ready (input a)) (ready [some (f a)]) t ∧
        t + 1 ≤ time.eval (input a).length) :
    TM2ComputableInPolyTime input Computability.encodeBool f where
  tm := machine p
  inputAlphabet := Equiv.refl Token
  outputAlphabet := Equiv.refl Bool
  time := time
  outputsFun a := by
    let t := Classical.choose (runs a)
    have ht := Classical.choose_spec (runs a)
    refine { steps := t+1, evals_in_steps := ?_, steps_le_m := ht.2 }
    change (flip bind (machine p).step)^[t+1]
      (some (initList (machine p) ((input a).map id))) =
      some (haltList (machine p) ([f a].map id))
    simp only [List.map_id]
    exact output_eq ht.1

end DolloMachine

-- DataStack

namespace DolloMachine
open Code Function

/-- Execution with an upper bound. -/
def Takes (p : Code) (x y : Store) (n : Nat) : Prop :=
  ∃ k, Exec p x y k ∧ k ≤ n

theorem Takes.mono {p : Code} {x : Store} {y : Store} {n : Nat} {m : Nat} (h : Takes p x y m) (le : m ≤ n) : Takes p x y n := by
  obtain ⟨k,e,b⟩ := h
  exact ⟨k,e,b.trans le⟩

theorem Takes.seq {p : Code} {q : Code} {x : Store} {y : Store} {z : Store} {n : Nat} {m : Nat} (a : Takes p x y m) (b : Takes q y z n) : Takes (.seq p q) x z (m+n) := by
  obtain ⟨i,pi,mi⟩ := a
  obtain ⟨j,qj,nj⟩ := b
  exact ⟨_,.seq pi qj,Nat.add_le_add mi nj⟩

theorem Takes.yes {p : Code} {q : Code} {x : Store} {y : Store} {n : Nat} {t : Test} (h : t.run x = true) (e : Takes p x y n) : Takes (.cond t p q) x y (1+n) := by
  obtain ⟨k,r,b⟩ := e
  exact ⟨_,.yes h r,Nat.add_le_add_left b _⟩

theorem Takes.no {p : Code} {q : Code} {x : Store} {y : Store} {n : Nat} {t : Test} (h : t.run x = false) (e : Takes q x y n) : Takes (.cond t p q) x y (1+n) := by
  obtain ⟨k,r,b⟩ := e
  exact ⟨_,.no h r,Nat.add_le_add_left b _⟩

theorem Takes.more {p : Code} {x : Store} {y : Store} {z : Store} {n : Nat} {m : Nat} {t : Test} (g : t.run x = true) (step : Takes p x y m) (rest : Takes (.loop t p) y z n) :
    Takes (.loop t p) x z (1+m+n) := by
  obtain ⟨i,e,b⟩ := step
  obtain ⟨j,r,c⟩ := rest
  exact ⟨_,.more g e r,Nat.add_le_add (Nat.add_le_add_left b _) c⟩

theorem Takes.stop {p : Code} {x : Store} {t : Test} (g : t.run x = false) : Takes (.loop t p) x x 1 :=
  ⟨_,.stop g,le_rfl⟩

theorem action {x : Store} {y : Store} {a : Action} (eq : a.run x = y) : Takes (.atom a) x y 1 :=
  ⟨1,eq ▸ Exec.atom a x,le_rfl⟩

inductive Data where
  | bit (b : Bool)
  | cell (a b : Data)
deriving DecidableEq

def Data.word : Data → Word
  | .bit b => [some b]
  | .cell a b => none :: (a.word ++ b.word)

def loads (w a b d : Word) : Store :=
  fun i => match i.val with
  | 0 => w
  | 1 => a
  | 2 => b
  | 3 => d
  | _ => []

theorem ready_loads (w : Word) : ready w = loads w [] [] [] := by
  funext i
  fin_cases i <;> rfl

def nonempty (k : Reg) : Test := ⟨k,Option.isSome⟩
def marker : Test := ⟨0,fun v => decide (v = some none)⟩
def drop (i : Reg) := Code.atom (.discard i)
def put (i : Reg) (c : Token) := Code.atom (.push i c)
def move (i j : Reg) := Code.atom (.readPush i j Option.join)
def idle := drop 6

theorem drop0 (x : Token) (w a b d : Word) :
    Takes (drop 0) (loads (x::w) a b d) (loads w a b d) 1 := by
  apply action
  funext i
  fin_cases i <;> rfl

theorem put0 (x : Token) (w a b d : Word) :
    Takes (put 0 x) (loads w a b d) (loads (x::w) a b d) 1 := by
  apply action
  funext i
  fin_cases i <;> rfl

theorem idle_ok (w a b d : Word) : Takes idle (loads w a b d) (loads w a b d) 1 := by
  apply action
  funext i
  fin_cases i <;> rfl

def collect (flag : Bool) (w acc : Word) := if flag then w.reverse ++ acc else acc

def record (u v : Bool) := Code.seq
  (if u then move 0 1 else idle) (if v then move 0 2 else idle)

theorem record_one (u v : Bool) (c : Token) (w a b d : Word) :
    Takes (record u v) (loads (c::w) a b d)
      (loads (c::w) (collect u [c] a) (collect v [c] b) d) 2 := by
  have left : Takes (if u then move 0 1 else idle) (loads (c::w) a b d)
      (loads (c::w) (collect u [c] a) b d) 1 := by
    cases u
    · exact idle_ok _ _ _ _
    · apply action
      funext i
      fin_cases i <;> rfl
  have right : Takes (if v then move 0 2 else idle)
      (loads (c::w) (collect u [c] a) b d)
      (loads (c::w) (collect u [c] a) (collect v [c] b) d) 1 := by
    cases v
    · exact idle_ok _ _ _ _
    · apply action
      funext i
      fin_cases i <;> rfl
  exact left.seq right

def consume (u v : Bool) := Code.seq (record u v)
  (.seq (.cond marker (put 3 none) (drop 3)) (drop 0))

def scanData (u v : Bool) := Code.loop (nonempty 3) (consume u v)

theorem consume_one (u v : Bool) (c : Token) (w a b d : Word) :
    Takes (consume u v) (loads (c::w) a b (none::d))
      (loads w (collect u [c] a) (collect v [c] b)
        (if c.isSome then d else none::none::d)) 5 := by
  let r := collect u [c] a
  let s := collect v [c] b
  let endD := if c.isSome then d else none::none::d
  have changeD : Takes (.cond marker (put 3 none) (drop 3))
      (loads (c::w) r s (none::d)) (loads (c::w) r s endD) 2 := by
    cases c with
    | none =>
      refine Takes.yes (n := 1) rfl ?_
      apply action
      funext i
      fin_cases i <;> rfl
    | some c =>
      refine Takes.no (n := 1) rfl ?_
      apply action
      funext i
      fin_cases i <;> rfl
  exact (record_one u v c w a b (none::d)).seq (changeD.seq (drop0 c w r s endD))

theorem collect_cat (f : Bool) (u v w : Word) :
    collect f v (collect f u w) = collect f (u ++ v) w := by
  cases f <;> simp [collect,List.reverse_append,List.append_assoc]

/-- A pending symbol represents one unread subtree. Reading a node creates
one extra pending subtree, and reading a bit discharges one. -/
theorem scan_aux (u v : Bool) (val : Data) (w a b d : Word)
    (endState : Store) {k : Nat}
    (tail : Takes (scanData u v)
      (loads w (collect u val.word a) (collect v val.word b) d) endState k) :
    Takes (scanData u v) (loads (val.word ++ w) a b (none::d))
      endState (6*val.word.length+k) := by
  induction val generalizing w a b d k with
  | bit c =>
    exact Takes.more (t := nonempty 3) rfl (consume_one u v (some c) w a b d) tail
  | cell x y left right =>
    let a₁ := collect u [none] a
    let b₁ := collect v [none] b
    have rest : Takes (scanData u v)
        (loads w (collect u y.word (collect u x.word a₁))
          (collect v y.word (collect v x.word b₁)) d) endState k := by
      simpa only [a₁,b₁,collect_cat,List.append_assoc,List.cons_append,List.nil_append,
        Data.word] using tail
    have ystep := right w _ _ d rest
    have xstep := left (y.word ++ w) a₁ b₁ (none::d) ystep
    have step := Takes.more (t := nonempty 3) (p := consume u v) rfl
      (consume_one u v none (x.word ++ (y.word ++ w)) a b d) xstep
    simp only [Data.word,List.length_cons,List.length_append,List.cons_append,List.append_assoc]
    exact step.mono (by omega)

def takeData (u v : Bool) := Code.seq (put 3 none) (scanData u v)

theorem take_ok (u v : Bool) (val : Data) (w a b : Word) :
    Takes (takeData u v) (loads (val.word ++ w) a b [])
      (loads w (collect u val.word a) (collect v val.word b) []) (6*val.word.length+2) := by
  have enter : Takes (put 3 none) (loads (val.word ++ w) a b [])
      (loads (val.word ++ w) a b [none]) 1 := by
    apply action
    funext i
    fin_cases i <;> rfl
  exact (enter.seq (scan_aux u v val w a b [] _
    (Takes.stop (t := nonempty 3) rfl))).mono (by omega)

end DolloMachine

namespace DolloMachine

def back (i : Reg) := Code.loop (nonempty i) (.seq (move i 0) (drop i))

theorem back1 (w a b : Word) :
    Takes (back 1) (loads w a b []) (loads (a.reverse ++ w) [] b []) (3*a.length+1) := by
  induction a generalizing w with
  | nil => exact Takes.stop (t := nonempty 1) rfl
  | cons c a ih =>
    have push : Takes (move 1 0) (loads w (c::a) b []) (loads (c::w) (c::a) b []) 1 := by
      apply action
      funext i
      fin_cases i <;> rfl
    have pop : Takes (drop 1) (loads (c::w) (c::a) b []) (loads (c::w) a b []) 1 := by
      apply action
      funext i
      fin_cases i <;> rfl
    have h := Takes.more (t := nonempty 1) rfl (push.seq pop) (ih (c::w))
    simp only [List.reverse_cons,List.length_cons,List.append_assoc,List.cons_append,List.nil_append]
    exact h.mono (by omega)

theorem back2 (w a b : Word) :
    Takes (back 2) (loads w a b []) (loads (b.reverse ++ w) a [] []) (3*b.length+1) := by
  induction b generalizing w with
  | nil => exact Takes.stop (t := nonempty 2) rfl
  | cons c b ih =>
    have push : Takes (move 2 0) (loads w a (c::b) []) (loads (c::w) a (c::b) []) 1 := by
      apply action
      funext i
      fin_cases i <;> rfl
    have pop : Takes (drop 2) (loads (c::w) a (c::b) []) (loads (c::w) a b []) 1 := by
      apply action
      funext i
      fin_cases i <;> rfl
    have h := Takes.more (t := nonempty 2) rfl (push.seq pop) (ih (c::w))
    simp only [List.reverse_cons,List.length_cons,List.append_assoc,List.cons_append,List.nil_append]
    exact h.mono (by omega)

def discardData := takeData false false
def dupData := Code.seq (takeData true true) (.seq (back 1) (back 2))
def swapData := Code.seq (takeData true false) (.seq (takeData false true)
  (.seq (back 1) (back 2)))

theorem discard_ok (x : Data) (w : Word) :
    Takes discardData (ready (x.word ++ w)) (ready w) (6*x.word.length+2) := by
  rw [ready_loads,ready_loads]
  exact take_ok false false x w [] []

theorem dup_ok (x : Data) (w : Word) :
    Takes dupData (ready (x.word ++ w)) (ready (x.word ++ (x.word ++ w)))
      (12*x.word.length+4) := by
  rw [ready_loads,ready_loads]
  have take := take_ok true true x w [] []
  simp [collect] at take
  have one := back1 w x.word.reverse x.word.reverse
  have two := back2 (x.word ++ w) [] x.word.reverse
  simp only [List.reverse_reverse,List.length_reverse] at one two
  exact (take.seq (one.seq two)).mono (by omega)

theorem swap_ok (x y : Data) (w : Word) :
    Takes swapData (ready (x.word ++ (y.word ++ w))) (ready (y.word ++ (x.word ++ w)))
      (9*(x.word.length+y.word.length)+6) := by
  rw [ready_loads,ready_loads]
  have first := take_ok true false x (y.word ++ w) [] []
  have second := take_ok false true y w x.word.reverse []
  simp [collect] at first second
  have one := back1 w x.word.reverse y.word.reverse
  have two := back2 (x.word ++ w) [] y.word.reverse
  simp only [List.reverse_reverse,List.length_reverse] at one two
  exact (first.seq (second.seq (one.seq two))).mono (by omega)

theorem push_ready (c : Token) (w : Word) :
    Takes (put 0 c) (ready w) (ready (c::w)) 1 := by
  rw [ready_loads,ready_loads]
  exact put0 _ _ _ _ _

theorem pop_ready (c : Token) (w : Word) :
    Takes (drop 0) (ready (c::w)) (ready w) 1 := by
  rw [ready_loads,ready_loads]
  exact drop0 _ _ _ _ _

theorem idle_ready (w : Word) : Takes idle (ready w) (ready w) 1 := by
  rw [ready_loads]
  exact idle_ok _ _ _ _

end DolloMachine

-- Poly

/- Polynomial-time operations on arbitrary families of encoded data. The
index need not be recoverable from the input. This is useful for carrying
invariants through a loop or a branch. -/
namespace DolloMachine
open Polynomial

abbrev Bound := Polynomial Nat

theorem eval_mono (p : Bound) {x y : Nat} (le : x ≤ y) :
    p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simpa only [eval_add] using Nat.add_le_add ha hb
  | monomial n a =>
    simp only [eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left le n)

def Data.size (x : Data) := x.word.length
@[simp] theorem size_bit (b : Bool) : (Data.bit b).size = 1 := rfl
@[simp] theorem size_cell (a b : Data) :
    (Data.cell a b).size = a.size + b.size + 1 := by
  simp [Data.size,Data.word]

def Step (p : Code) (x y : Data) (budget : Nat) : Prop :=
  y.size ≤ budget ∧ ∀ w, Takes p (ready (x.word ++ w)) (ready (y.word ++ w)) budget

def Poly {I : Type} (x y : I → Data) : Prop :=
  ∃ (p : Code) (b : Bound), ∀ i, Step p (x i) (y i) (b.eval (x i).size)

theorem Poly.reindex {I : Type} {J : Type} {x : I → Data} {y : I → Data} (h : Poly x y) (f : J → I) :
    Poly (fun j => x (f j)) (fun j => y (f j)) := by
  obtain ⟨p,b,e⟩ := h
  exact ⟨p,b,fun j => e (f j)⟩

theorem Poly.id {I : Type} (x : I → Data) : Poly x x := by
  refine ⟨idle,X+C 1,?_⟩
  intro i
  simp only [Step,eval_add,eval_X,eval_C]
  exact ⟨by omega,fun w => (idle_ready _).mono (by omega)⟩

theorem Poly.trans {I : Type} {x : I → Data} {y : I → Data} {z : I → Data} (h : Poly x y) (k : Poly y z) : Poly x z := by
  obtain ⟨p,b,hp⟩ := h
  obtain ⟨q,d,hq⟩ := k
  refine ⟨.seq p q,b+d.comp b,?_⟩
  intro i
  have le := eval_mono d (hp i).1
  simp only [Step,eval_add,eval_comp]
  exact ⟨(hq i).1.trans (by omega),fun w =>
    (((hp i).2 w).seq ((hq i).2 w)).mono (by omega)⟩

def pushWord : Word → Code
  | [] => idle
  | a::l => .seq (pushWord l) (put 0 a)

theorem push_word (u w : Word) :
    Takes (pushWord u) (ready w) (ready (u++w)) (u.length+1) := by
  induction u with
  | nil => exact idle_ready w
  | cons a l ih => exact ih.seq (push_ready a (l++w))

theorem Poly.const {I : Type} (x : I → Data) (a : Data) : Poly x (fun _ => a) := by
  refine ⟨.seq discardData (pushWord a.word),C 6*X + C (a.size+3),?_⟩
  intro i
  simp only [Step,Data.size,eval_add,eval_mul,eval_C,eval_X]
  exact ⟨by omega,fun w => ((discard_ok (x i) w).seq (push_word a.word w)).mono (by omega)⟩

def both (p q : Code) := Code.seq dupData (.seq p
  (.seq swapData (.seq q (.seq swapData (put 0 none)))))

theorem both_ok {a b c : Data} {p q : Code} {m n : Nat}
    (h : Step p a b m) (k : Step q a c n) :
    Step (both p q) a (.cell b c) (100*(a.size+m+n+1)) := by
  have hb := h.1
  have hc := k.1
  refine ⟨by rw [size_cell]; omega,?_⟩
  intro w
  have r := (dup_ok a w).seq ((h.2 (a.word ++ w)).seq
    ((swap_ok b a w).seq ((k.2 (b.word ++ w)).seq
      ((swap_ok c b w).seq (push_ready none (b.word ++ (c.word ++ w)))))))
  simp only [Data.word,List.cons_append,List.append_assoc]
  apply r.mono
  unfold Data.size at *
  omega

theorem Poly.pair {I : Type} {x : I → Data} {y : I → Data} {z : I → Data} (h : Poly x y) (k : Poly x z) :
    Poly x (fun i => Data.cell (y i) (z i)) := by
  obtain ⟨p,b,hp⟩ := h
  obtain ⟨q,d,hq⟩ := k
  refine ⟨both p q,C 100*(X+b+d+C 1),?_⟩
  intro i
  simp only [eval_add,eval_mul,eval_C,eval_X]
  exact both_ok (hp i) (hq i)

theorem Poly.left {I : Type} (x y : I → Data) : Poly (fun i => Data.cell (x i) (y i)) x := by
  refine ⟨.seq (drop 0) (.seq swapData discardData),C 20*X,?_⟩
  intro i
  simp only [Step,eval_mul,eval_C,eval_X,size_cell]
  refine ⟨by omega,?_⟩
  intro w
  let a := x i
  let b := y i
  have r := (pop_ready none (a.word ++ (b.word ++ w))).seq
    ((swap_ok a b w).seq (discard_ok b (a.word ++ w)))
  simp only [Data.word,List.cons_append,List.append_assoc]
  apply r.mono
  unfold a b Data.size
  omega

theorem Poly.right {I : Type} (x y : I → Data) : Poly (fun i => Data.cell (x i) (y i)) y := by
  refine ⟨.seq (drop 0) discardData,C 10*X,?_⟩
  intro i
  simp only [Step,eval_mul,eval_C,eval_X,size_cell]
  refine ⟨by omega,?_⟩
  intro w
  have r := (pop_ready none ((x i).word ++ ((y i).word ++ w))).seq
    (discard_ok (x i) ((y i).word ++ w))
  simp only [Data.word,List.cons_append,List.append_assoc]
  apply r.mono
  unfold Data.size
  omega

end DolloMachine

-- Loop

namespace DolloMachine
open Polynomial

def isCell : Data → Bool
  | .bit _ => false
  | .cell _ _ => true

def payload (g a : Data) (tail : Word) := g.word ++ (a.word ++ tail)

theorem marked (g a : Data) (w : Word) :
    marker.run (ready (payload g a w)) = isCell g := by
  cases g <;> rfl

theorem word_cell (g a : Data) (w : Word) :
    (Data.cell g a).word ++ w = none :: payload g a w := by
  simp [payload,Data.word,List.append_assoc]

def pass (p : Code) := Code.seq (put 0 none) (.seq p (drop 0))
def repeatBody (p : Code) := Code.loop marker (pass p)
def iterate (p : Code) := Code.seq (drop 0) (.seq (repeatBody p) (drop 0))

theorem pass_step {p : Code} {k : Nat} {g : Data} {a : Data} {g' : Data} {a' : Data} (h : Step p (.cell g a) (.cell g' a') k) (w : Word) :
    Takes (pass p) (ready (payload g a w)) (ready (payload g' a' w)) (1+(k+1)) := by
  have e := h.2 w
  rw [word_cell,word_cell] at e
  exact (push_ready none _).seq (e.seq (pop_ready none _))

theorem loop_word {p : Code} {k : Nat} (g a : Nat → Data) (n : Nat) (w : Word)
    (stop : isCell (g 0) = false)
    (more : ∀ j < n, isCell (g (j+1)) = true)
    (steps : ∀ j < n, Step p (.cell (g (j+1)) (a (j+1))) (.cell (g j) (a j)) k) :
    Takes (repeatBody p) (ready (payload (g n) (a n) w))
      (ready (payload (g 0) (a 0) w)) (n*(k+3)+1) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact Takes.stop (t := marker) ((marked _ _ _).trans stop)
  | succ n ih =>
    have rest := ih (fun i h => more i (by omega)) (fun i h => steps i (by omega))
    have r := Takes.more (t := marker) ((marked _ _ _).trans (more n (by omega)))
      (pass_step (steps n (by omega)) w) rest
    exact r.mono (by rw [Nat.succ_mul]; omega)

theorem loop_cost {p : Code} {k : Nat} (g a : Nat → Data) (n : Nat) (w : Word)
    (stop : isCell (g 0) = false)
    (more : ∀ j < n, isCell (g (j+1)) = true)
    (steps : ∀ j < n, Step p (.cell (g (j+1)) (a (j+1))) (.cell (g j) (a j)) k) :
    Takes (iterate p) (ready ((Data.cell (g n) (a n)).word ++ w))
      (ready ((a 0).word ++ w)) (n*(k+3)+3) := by
  rw [word_cell]
  have r := loop_word g a n w stop more steps
  have last : Takes (drop 0) (ready (payload (g 0) (a 0) w))
      (ready ((a 0).word ++ w)) 1 := by
    cases eq : g 0 with
    | bit b => exact pop_ready _ _
    | cell u v => rw [eq] at stop; cases stop
  exact ((pop_ready none _).seq (r.seq last)).mono (by omega)

abbrev Tick {I : Type} (n : I → Nat) := (i : I) × Fin (n i)

/-- The step program sees the unread control value and the current accumulator.
The output can be as large as a specified polynomial of the *initial* size. -/
theorem bounded_loop {I : Type} (x : I → Data) (g a : I → Nat → Data) (n : I → Nat)
    (init : Poly x (fun i => .cell (g i (n i)) (a i (n i))))
    (stop : ∀ i, isCell (g i 0) = false)
    (more : ∀ i j, j < n i → isCell (g i (j+1)) = true)
    (step : Poly (fun u : Tick n => Data.cell (g u.1 (u.2.val+1)) (a u.1 (u.2.val+1)))
                 (fun u : Tick n => Data.cell (g u.1 u.2.val) (a u.1 u.2.val)))
    (steps size : Bound)
    (time : ∀ i, n i ≤ steps.eval (x i).size)
    (space : ∀ i j, j ≤ n i → (Data.cell (g i j) (a i j)).size ≤ size.eval (x i).size) :
    Poly x (fun i => a i 0) := by
  obtain ⟨setup,b,inits⟩ := init
  obtain ⟨p,q,body⟩ := step
  refine ⟨.seq setup (iterate p),b + size + steps * (q.comp size + C 3) + C 3,?_⟩
  intro i
  have last := space i 0 (Nat.zero_le _)
  rw [size_cell] at last
  let top := size.eval (x i).size
  have h (j : Nat) (hj : j < n i) :
      Step p (.cell (g i (j+1)) (a i (j+1))) (.cell (g i j) (a i j)) (q.eval top) := by
    have he := body ⟨i,⟨j,hj⟩⟩
    have le := eval_mono q (space i (j+1) hj)
    exact ⟨he.1.trans le,fun w => (he.2 w).mono le⟩
  simp only [Step,eval_add,eval_mul,eval_C,eval_comp]
  refine ⟨by omega,?_⟩
  intro w
  have r := loop_cost (g i) (a i) (n i) w (stop i) (more i) h
  have bound := Nat.mul_le_mul_right (q.eval top+3) (time i)
  apply ((inits i).2 w).seq r |>.mono
  unfold top at *
  omega

end DolloMachine

-- Branch

namespace DolloMachine
open Polynomial

def TrueBit : Test := ⟨0,fun v => v.join.getD false⟩

theorem Poly.fst {I : Type} {x : I → Data} {y : I → Data} {z : I → Data} (h : Poly x (fun i => .cell (y i) (z i))) : Poly x y :=
  h.trans (Poly.left y z)
theorem Poly.snd {I : Type} {x : I → Data} {y : I → Data} {z : I → Data} (h : Poly x (fun i => .cell (y i) (z i))) : Poly x z :=
  h.trans (Poly.right y z)

theorem Poly.congr {I : Type} {x : I → Data} {y : I → Data} {z : I → Data} (h : Poly x y) (f : ∀ i, y i = z i) : Poly x z :=
  (funext f : y = z) ▸ h

def outputBit (b : Bool) := Code.seq discardData (put 0 (some b))

theorem bit_eval (v : Data) (w : Word) (b : Bool) :
    Takes (outputBit b) (ready (v.word ++ w)) (ready (some b :: w)) (6*v.size+3) :=
  (discard_ok v w).seq (push_ready _ _)

theorem Poly.cellTest {I : Type} {x : I → Data} {y : I → Data} (h : Poly x y) :
    Poly x (fun i => Data.bit (isCell (y i))) := by
  apply h.trans
  refine ⟨.cond marker (outputBit true) (outputBit false),C 6*X+C 4,?_⟩
  intro i
  simp only [Step,size_bit,eval_add,eval_mul,eval_C,eval_X]
  refine ⟨by omega,?_⟩
  intro w
  have test : marker.run (ready ((y i).word ++ w)) = isCell (y i) := by
    cases y i <;> rfl
  cases b : isCell (y i) with
  | false => exact (Takes.no (test.trans b) (bit_eval (y i) w false)).mono (by omega)
  | true => exact (Takes.yes (test.trans b) (bit_eval (y i) w true)).mono (by omega)

def branch (p q : Code) := Code.seq (drop 0)
  (.cond TrueBit (.seq (drop 0) p) (.seq (drop 0) q))

theorem branch_cost {p q : Code} {v out : Data} {b : Bool} {m n : Nat}
    (t : b = true → Step p v out m) (f : b = false → Step q v out n) :
    Step (branch p q) (.cell (.bit b) v) out (m+n+3) := by
  have init (w : Word) (c : Bool) := pop_ready none (some c :: (v.word ++ w))
  have dropBit (w : Word) (c : Bool) := pop_ready (some c) (v.word ++ w)
  cases b with
  | true =>
    have h := t rfl
    refine ⟨h.1.trans (by omega),?_⟩
    intro w
    have e : TrueBit.run (ready (some true :: (v.word ++ w))) = true := rfl
    have r := Takes.yes (q := Code.seq (drop 0) q) e ((dropBit w true).seq (h.2 w))
    exact ((init w true).seq r).mono (by omega)
  | false =>
    have h := f rfl
    refine ⟨h.1.trans (by omega),?_⟩
    intro w
    have e : TrueBit.run (ready (some false :: (v.word ++ w))) = false := rfl
    have r := Takes.no (p := Code.seq (drop 0) p) e ((dropBit w false).seq (h.2 w))
    exact ((init w false).seq r).mono (by omega)

theorem Poly.byCases {I : Type} {x : I → Data} {y : I → Data} {c : I → Bool} (test : Poly x (fun i => Data.bit (c i)))
    (t : Poly (fun i : {i // c i = true} => x i.val) (fun i => y i.val))
    (f : Poly (fun i : {i // c i = false} => x i.val) (fun i => y i.val)) :
    Poly x y := by
  apply (test.pair (Poly.id x)).trans
  obtain ⟨p,m,hp⟩ := t
  obtain ⟨q,n,hq⟩ := f
  refine ⟨branch p q,m+n+C 3,?_⟩
  intro i
  simp only [eval_add,eval_C]
  apply branch_cost
  · intro ci
    have le := eval_mono m (show (x i).size ≤ (Data.cell (.bit (c i)) (x i)).size by
      rw [size_cell]; omega)
    have h := hp ⟨i,ci⟩
    exact ⟨h.1.trans le,fun w => (h.2 w).mono le⟩
  · intro ci
    have le := eval_mono n (show (x i).size ≤ (Data.cell (.bit (c i)) (x i)).size by
      rw [size_cell]; omega)
    have h := hq ⟨i,ci⟩
    exact ⟨h.1.trans le,fun w => (h.2 w).mono le⟩

theorem Poly.ite {I : Type} {x : I → Data} {y : I → Data} {z : I → Data} {c : I → Bool} (test : Poly x (fun i => Data.bit (c i)))
    (t : Poly x y) (f : Poly x z) :
    Poly x (fun i => if c i then y i else z i) := by
  apply test.byCases
  · exact (t.reindex Subtype.val).congr (fun i => by simp [i.property])
  · exact (f.reindex Subtype.val).congr (fun i => by simp [i.property])

theorem Poly.not {I : Type} {x : I → Data} {c : I → Bool} (t : Poly x (fun i => Data.bit (c i))) :
    Poly x (fun i => Data.bit (!c i)) := by
  exact (t.ite (Poly.const x (.bit false)) (Poly.const x (.bit true))).congr
    (fun i => by cases c i <;> rfl)

theorem Poly.and {I : Type} {x : I → Data} {c d : I → Bool} (t : Poly x (fun i => Data.bit (c i)))
    (u : Poly x (fun i => Data.bit (d i))) :
    Poly x (fun i => Data.bit (c i && d i)) := by
  exact (t.ite u (Poly.const x (.bit false))).congr (fun i => by cases c i <;> rfl)

theorem Poly.or {I : Type} {x : I → Data} {c d : I → Bool} (t : Poly x (fun i => Data.bit (c i)))
    (u : Poly x (fun i => Data.bit (d i))) :
    Poly x (fun i => Data.bit (c i || d i)) := by
  exact (t.ite (Poly.const x (.bit true)) u).congr (fun i => by cases c i <;> rfl)

theorem Poly.length_bound {I : Type} {x : I → Data} {y : I → Data} (h : Poly x y) :
    ∃ b : Bound, ∀ i, (y i).size ≤ b.eval (x i).size := by
  obtain ⟨_,b,r⟩ := h
  exact ⟨b,fun i => (r i).1⟩

end DolloMachine

-- ScanList
namespace DolloMachine
open Polynomial

def pack {β : Type} (e : β → Data) : List β → Data
  | [] => .bit false
  | h::t => .cell (e h) (pack e t)

theorem pack_len {β : Type} (e : β → Data) (xs : List β) : xs.length ≤ (pack e xs).size := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons h t ih => rw [List.length_cons,pack,size_cell]; omega

theorem pack_append {β : Type} (e : β → Data) (xs ys : List β) :
    (pack e (xs ++ ys)).size + 1 = (pack e xs).size + (pack e ys).size := by
  induction xs with
  | nil => simp [pack,Nat.add_comm]
  | cons h t ih =>
    simp only [List.cons_append,pack,size_cell]
    omega

theorem pack_suffix {β : Type} (e : β → Data) (xs : List β) (k : Nat) :
    (pack e (xs.drop k)).size ≤ (pack e xs).size := by
  have h := pack_append e (xs.take k) (xs.drop k)
  rw [List.take_append_drop] at h
  have pos : 0 < (pack e (xs.take k)).size := by
    cases xs.take k <;> simp [pack]
  omega

structure Cut {I : Type} {A : I → Type} (l : ∀ i, List (A i)) where
  index : I
  before : List (A index)
  head : A index
  after : List (A index)
  split : l index = before ++ head::after

def lengths {I : Type} {A : I → Type} (l : ∀ i, List (A i)) (i : I) := (l i).length

def pos {I : Type} {A : I → Type} (l : ∀ i, List (A i)) (u : Tick (lengths l)) : Nat :=
  (l u.1).length - (u.2.val+1)

theorem pos_lt {I : Type} {A : I → Type} (l : ∀ i, List (A i)) (u : Tick (lengths l)) :
    pos l u < (l u.1).length := by
  have lt : u.2.val < (l u.1).length := u.2.isLt
  unfold pos
  omega

def splitAt {I : Type} {A : I → Type} (l : ∀ i, List (A i)) (u : Tick (lengths l)) : Cut l where
  index := u.1
  before := (l u.1).take (pos l u)
  head := (l u.1)[pos l u]'(pos_lt l u)
  after := (l u.1).drop (pos l u + 1)
  split := by
    rw [← List.drop_eq_getElem_cons (pos_lt l u),List.take_append_drop]

def stage {I : Type} {A : I → Type} (l : ∀ i, List (A i)) (e : ∀ i, A i → Data)
    (acc : ∀ i, List (A i) → Data) (c : Cut l) : Data :=
  .cell (.cell (e c.index c.head) (pack (e c.index) c.after)) (acc c.index c.before)

/-- Scan a list, maintaining a result for each prefix. A Cut supplies one
element and its suffix. Its prefix is available only through the accumulator. -/
theorem scanList {I : Type} {A : I → Type} (x : I → Data) (l : ∀ i, List (A i)) (e : ∀ i, A i → Data)
    (acc : ∀ i, List (A i) → Data)
    (input : Poly x (fun i => pack (e i) (l i)))
    (init : Poly x (fun i => acc i []))
    (step : Poly (stage l e acc) (fun c => acc c.index (c.before ++ [c.head])))
    (b : Bound)
    (space : ∀ i p q, l i = p ++ q → (acc i p).size ≤ b.eval (x i).size) :
    Poly x (fun i => acc i (l i)) := by
  let g (i : I) (r : Nat) := pack (e i) ((l i).drop ((l i).length-r))
  let a (i : I) (r : Nat) := acc i ((l i).take ((l i).length-r))
  obtain ⟨d,ld⟩ := input.length_bound
  have start : Poly x (fun i => .cell (g i (lengths l i)) (a i (lengths l i))) := by
    simpa [g,a,lengths] using input.pair init
  have halt (i : I) : isCell (g i 0) = false := by
    simp [g,pack,isCell]
  have cont (i : I) (j : Nat) (hj : j < lengths l i) : isCell (g i (j+1)) = true := by
    have lt : (l i).length - (j+1) < (l i).length := by unfold lengths at hj; omega
    unfold g
    rw [List.drop_eq_getElem_cons lt]
    rfl
  let states (u : Tick (lengths l)) := Data.cell (g u.1 (u.2.val+1)) (a u.1 (u.2.val+1))
  have same (u : Tick (lengths l)) :
      states u = stage l e acc (splitAt l u) := by
    change Data.cell (pack (e u.1) ((l u.1).drop (pos l u))) _ = _
    rw [List.drop_eq_getElem_cons (pos_lt l u)]
    rfl
  have nextPos (u : Tick (lengths l)) :
      (l u.1).length-u.2.val = pos l u+1 := by
    have lt : u.2.val < (l u.1).length := u.2.isLt
    unfold pos
    omega
  have onestep : Poly states (fun u => Data.cell (g u.1 u.2.val) (a u.1 u.2.val)) := by
    have atCut := (Poly.id states).congr same
    have updated := atCut.trans (step.reindex (splitAt l))
    have tail : Poly states (fun u => pack (e (splitAt l u).index) (splitAt l u).after) := by
      unfold stage at atCut
      exact atCut.fst.snd
    apply (tail.pair updated).congr
    intro u
    unfold g a
    rw [nextPos u,List.take_succ_eq_append_getElem (pos_lt l u)]
    rfl
  have h := bounded_loop x g a (lengths l) start halt cont onestep d (d+b+C 1)
    (fun i => (pack_len (e i) (l i)).trans (ld i)) (by
      intro i j _
      rw [size_cell,eval_add,eval_add,eval_C]
      exact Nat.add_le_add_right (Nat.add_le_add
        ((pack_suffix (e i) (l i) _).trans (ld i))
        (space i _ _ (List.take_append_drop _ _).symm)) 1)
  exact h.congr (fun i => by simp [a])

end DolloMachine

-- ListOps
namespace DolloMachine
open Polynomial

theorem pack_positive {β : Type} (e : β → Data) (xs : List β) :
    0 < (pack e xs).size := by
  cases xs <;> simp [pack]

theorem pack_initial {β : Type} (e : β → Data) (p q : List β) :
    (pack e p).size ≤ (pack e (p++q)).size := by
  have h := pack_append e p q
  have pos := pack_positive e q
  omega

theorem pack_element {β : Type} (e : β → Data) (xs : List β) {v : β} (mem : v ∈ xs) :
    (e v).size ≤ (pack e xs).size := by
  induction xs with
  | nil => cases mem
  | cons h t ih =>
    rw [pack,size_cell]
    rcases List.mem_cons.mp mem with rfl|m
    · omega
    · exact (ih m).trans (by omega)

theorem pack_reverse {β : Type} (e : β → Data) (xs : List β) :
    (pack e xs.reverse).size = (pack e xs).size := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    rw [List.reverse_cons,pack,size_cell]
    have sum := pack_append e t.reverse [h]
    simp only [pack,size_bit,size_cell] at sum
    omega

theorem pack_bound {β : Type} (e : β → Data) (xs : List β) (M : Nat)
    (bound : ∀ v ∈ xs, (e v).size ≤ M) :
    (pack e xs).size ≤ xs.length*(M+1)+1 := by
  induction xs with
  | nil => simp [pack]
  | cons h t ih =>
    have a := bound h (by simp)
    have b := ih (fun v m => bound v (List.mem_cons_of_mem _ m))
    rw [pack,size_cell,List.length_cons,Nat.succ_mul]
    omega

theorem Poly.reverse {I : Type} {A : I → Type} {x : I → Data} {l : ∀ i, List (A i)} {e : ∀ i, A i → Data}
    (h : Poly x (fun i => pack (e i) (l i))) :
    Poly x (fun i => pack (e i) (l i).reverse) := by
  obtain ⟨d,ld⟩ := h.length_bound
  refine scanList x l e (fun i p => pack (e i) p.reverse)
    h (Poly.const _ (.bit false)) ?_ d ?_
  · let inp := stage l e (fun i p => pack (e i) p.reverse)
    have h0 := Poly.id inp
    unfold inp stage at h0
    exact (h0.fst.fst.pair h0.snd).congr (fun c => by simp [List.reverse_append,pack])
  · intro i p q eq
    rw [pack_reverse]
    exact (pack_initial (e i) p q).trans (by rw [← eq]; exact ld i)

theorem Poly.append {I : Type} {A : I → Type} {x : I → Data} {l r : ∀ i, List (A i)} {e : ∀ i, A i → Data}
    (h : Poly x (fun i => pack (e i) (l i))) (k : Poly x (fun i => pack (e i) (r i))) :
    Poly x (fun i => pack (e i) (l i ++ r i)) := by
  obtain ⟨b,hb⟩ := h.length_bound
  obtain ⟨d,hd⟩ := k.length_bound
  let acc (i : I) (p : List (A i)) := pack (e i) (p.reverse ++ r i)
  have step : Poly (stage (fun i => (l i).reverse) e acc)
      (fun c => acc c.index (c.before ++ [c.head])) := by
    have y := Poly.id (stage (fun i => (l i).reverse) e acc)
    unfold stage at y
    exact (y.fst.fst.pair y.snd).congr (fun c => by simp [acc,List.reverse_append,pack])
  have bound (i : I) (p q : List (A i)) (eq : (l i).reverse=p++q) :
      (acc i p).size ≤ (b+d).eval (x i).size := by
    have a := pack_initial (e i) p q
    rw [← eq,pack_reverse] at a
    have u := pack_append (e i) p.reverse (r i)
    rw [pack_reverse] at u
    unfold acc
    rw [eval_add]
    have p1 := hb i
    have p2 := hd i
    omega
  have res := scanList x (fun i => (l i).reverse) e acc h.reverse k step (b+d) bound
  exact res.congr (fun i => by simp [acc])

structure Entry {I : Type} {A : I → Type} (l : ∀ i, List (A i)) where
  i : I
  val : A i
  mem : val ∈ l i

def atEntry {I : Type} {A : I → Type} (x : I → Data) (l : ∀ i, List (A i)) (e : ∀ i, A i → Data)
    (u : Entry l) : Data := .cell (x u.i) (e u.i u.val)

def Cut.entry {I : Type} {A : I → Type} {l : ∀ i, List (A i)} (c : Cut l) : Entry l :=
  ⟨c.index,c.head,by rw [c.split]; simp⟩

theorem Poly.each {I : Type} {A : I → Type} {x : I → Data} {l : ∀ i, List (A i)} {e : ∀ i, A i → Data} {y : Entry l → Data}
    (h : Poly x (fun i => pack (e i) (l i))) (k : Poly (atEntry x l e) y) :
    ∃ b : Bound, ∀ u, (y u).size ≤ b.eval (x u.i).size := by
  obtain ⟨b,hb⟩ := h.length_bound
  obtain ⟨d,hd⟩ := k.length_bound
  refine ⟨d.comp (X+b+C 1),?_⟩
  intro u
  rw [eval_comp,eval_add,eval_add,eval_X,eval_C]
  apply (hd u).trans
  apply eval_mono
  rw [atEntry,size_cell]
  have le := (pack_element (e u.i) (l u.i) u.mem).trans (hb u.i)
  omega

theorem Poly.map {I : Type} {A : I → Type} {x : I → Data} {l : ∀ i, List (A i)} {e d : ∀ i, A i → Data}
    (h : Poly x (fun i => pack (e i) (l i)))
    (f : Poly (atEntry x l e) (fun u => d u.i u.val)) :
    Poly x (fun i => pack (d i) (l i)) := by
  obtain ⟨a,ha⟩ := h.length_bound
  obtain ⟨b,hb⟩ := h.each f
  let acc (i : I) (p : List (A i)) := Data.cell (x i) (pack (d i) p.reverse)
  have step : Poly (stage l e acc) (fun c => acc c.index (c.before ++ [c.head])) := by
    have z := Poly.id (stage l e acc)
    unfold stage acc at z
    have v := z.snd.fst
    have entry := v.pair z.fst.fst
    have y := entry.trans (f.reindex (fun c : Cut l => c.entry))
    exact (v.pair (y.pair z.snd.snd)).congr (fun c => by simp [acc,Cut.entry,pack])
  let budget : Bound := X + a*(b+C 1) + C 2
  have bound (i : I) (p q : List (A i)) (eq : l i=p++q) :
      (acc i p).size ≤ budget.eval (x i).size := by
    have lp := (pack_len (e i) (l i)).trans (ha i)
    rw [eq,List.length_append] at lp
    have boundP := pack_bound (d i) p (b.eval (x i).size)
      (fun v m => hb ⟨i,v,by rw [eq]; exact List.mem_append_left _ m⟩)
    have mul := Nat.mul_le_mul_right (b.eval (x i).size + 1)
      (show p.length ≤ a.eval (x i).size by omega)
    simp only [acc,size_cell,pack_reverse,budget,eval_add,eval_X,eval_C,eval_mul]
    omega
  have res := scanList x l e acc h ((Poly.id x).pair (Poly.const x (.bit false)))
    step budget bound
  unfold acc at res
  exact (Poly.reverse (l := fun i => (l i).reverse) (e := d) res.snd).congr
    (fun i => by simp)

end DolloMachine

namespace DolloMachine
open Polynomial

theorem Poly.any {I : Type} {A : I → Type} {x : I → Data} {l : ∀ i, List (A i)} {e : ∀ i, A i → Data} {test : ∀ i, A i → Bool} (h : Poly x (fun i => pack (e i) (l i)))
    (f : Poly (atEntry x l e) (fun u => .bit (test u.i u.val))) :
    Poly x (fun i => .bit ((l i).any (test i))) := by
  let acc (i : I) (p : List (A i)) := Data.cell (x i) (.bit (p.any (test i)))
  have step : Poly (stage l e acc) (fun c => acc c.index (c.before ++ [c.head])) := by
    have z := Poly.id (stage l e acc)
    unfold stage acc at z
    have v := z.snd.fst
    have y := (v.pair z.fst.fst).trans (f.reindex (fun c : Cut l => c.entry))
    exact (v.pair (z.snd.snd.or y)).congr (fun c => by simp [acc,Cut.entry,List.any_append])
  have res := scanList x l e acc h ((Poly.id x).pair (Poly.const x (.bit false)))
    step (X+C 2) (by
      intro i p q _
      simp only [acc,size_cell,size_bit,eval_add,eval_X,eval_C]
      omega)
  exact res.snd

theorem Poly.all {I : Type} {A : I → Type} {x : I → Data} {l : ∀ i, List (A i)} {e : ∀ i, A i → Data} {test : ∀ i, A i → Bool} (h : Poly x (fun i => pack (e i) (l i)))
    (f : Poly (atEntry x l e) (fun u => .bit (test u.i u.val))) :
    Poly x (fun i => .bit ((l i).all (test i))) := by
  let acc (i : I) (p : List (A i)) := Data.cell (x i) (.bit (p.all (test i)))
  have step : Poly (stage l e acc) (fun c => acc c.index (c.before ++ [c.head])) := by
    have z := Poly.id (stage l e acc)
    unfold stage acc at z
    have v := z.snd.fst
    have y := (v.pair z.fst.fst).trans (f.reindex (fun c : Cut l => c.entry))
    exact (v.pair (z.snd.snd.and y)).congr (fun c => by simp [acc,Cut.entry,List.all_append])
  have res := scanList x l e acc h ((Poly.id x).pair (Poly.const x (.bit true)))
    step (X+C 2) (by
      intro i p q _
      simp only [acc,size_cell,size_bit,eval_add,eval_X,eval_C]
      omega)
  exact res.snd

theorem pack_filter {β : Type} (e : β → Data) (p : β → Bool) (l : List β) :
    (pack e (l.filter p)).size ≤ (pack e l).size := by
  induction l with
  | nil => exact le_rfl
  | cons h t ih =>
    cases hp : p h <;> simp only [List.filter_cons,hp,Bool.false_eq_true,
      if_true,if_false,pack,size_cell] <;> omega

theorem Poly.filter {I : Type} {A : I → Type} {x : I → Data} {l : ∀ i, List (A i)} {e : ∀ i, A i → Data} {test : ∀ i, A i → Bool} (h : Poly x (fun i => pack (e i) (l i)))
    (f : Poly (atEntry x l e) (fun u => .bit (test u.i u.val))) :
    Poly x (fun i => pack (e i) ((l i).filter (test i))) := by
  obtain ⟨d,hd⟩ := h.length_bound
  let acc (i : I) (p : List (A i)) := Data.cell (x i) (pack (e i) (p.filter (test i)).reverse)
  have step : Poly (stage l e acc) (fun c => acc c.index (c.before ++ [c.head])) := by
    have z := Poly.id (stage l e acc)
    unfold stage acc at z
    have v := z.snd.fst
    have y := (v.pair z.fst.fst).trans (f.reindex (fun c : Cut l => c.entry))
    have choose := y.ite (z.fst.fst.pair z.snd.snd) z.snd.snd
    apply (v.pair choose).congr
    intro c
    cases ht : test c.index c.head <;> simp [acc,Cut.entry,List.filter_append,ht,pack]
  have res := scanList x l e acc h ((Poly.id x).pair (Poly.const x (.bit false)))
    step (X+d+C 1) (by
      intro i p q eq
      simp only [acc,size_cell,pack_reverse,eval_add,eval_X,eval_C]
      have j := (pack_filter (e i) (test i) p).trans (pack_initial (e i) p q)
      rw [← eq] at j
      have ub := hd i
      omega)
  unfold acc at res
  exact (Poly.reverse (l := fun i => ((l i).filter (test i)).reverse) (e := e) res.snd).congr
    (fun i => by simp)

end DolloMachine

-- Unary

namespace DolloMachine
open Polynomial

def num : Nat → Data
  | 0 => .bit false
  | n+1 => .cell (.bit false) (num n)

@[simp] theorem size_num (n : Nat) : (num n).size = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [num,size_cell,size_bit,ih]; omega

theorem Poly.succ {I : Type} {x : I → Data} {n : I → Nat} (h : Poly x (fun i => num (n i))) :
    Poly x (fun i => num (n i + 1)) :=
  (Poly.const _ (.bit false)).pair h

theorem Poly.pred {I : Type} {x : I → Data} {n : I → Nat} (h : Poly x (fun i => num (n i))) :
    Poly x (fun i => num (n i - 1)) := by
  apply h.cellTest.byCases
  · have h' : Poly (fun i : {i // isCell (num (n i)) = true} => x i.val)
        (fun i => .cell (.bit false) (num (n i.val-1))) := by
      apply (h.reindex Subtype.val).congr
      intro u
      have p := u.property
      cases e : n u.val with
      | zero => rw [e] at p; cases p
      | succ j => rfl
    exact h'.snd
  · apply (Poly.const _ (num 0)).congr
    intro u
    have p := u.property
    cases e : n u.val with
    | zero => rfl
    | succ j => rw [e] at p; cases p

/-- Count up from zero while consuming a unary counter. -/
theorem countLoop {I : Type} (x : I → Data) (n : I → Nat) (a : I → Nat → Data)
    (counter : Poly x (fun i => num (n i)))
    (init : Poly x (fun i => a i 0))
    (step : Poly (fun u : Tick n => a u.1 u.2.val) (fun u => a u.1 (u.2.val+1)))
    (b : Bound) (bound : ∀ i j, j ≤ n i → (a i j).size ≤ b.eval (x i).size) :
    Poly x (fun i => a i (n i)) := by
  obtain ⟨q,hq⟩ := counter.length_bound
  let rev (u : Tick n) : Tick n :=
    ⟨u.1,⟨n u.1 - (u.2.val + 1),by have := u.2.isLt; omega⟩⟩
  let state (i : I) (j : Nat) := a i (n i - j)
  have c := bounded_loop x (fun _ => num) state n
    (counter.pair (init.congr (fun i => by simp [state])))
    (fun _ => rfl) (fun _ _ _ => rfl) (by
      have y := Poly.id (fun u : Tick n => Data.cell
        (.cell (.bit false) (num u.2.val)) (state u.1 (u.2.val+1)))
      apply (y.fst.snd.pair (y.snd.trans (step.reindex rev))).congr
      intro u
      have lt := u.2.isLt
      have eq : n u.1 - (u.2.val+1) + 1 = n u.1 - u.2.val := by omega
      simp [rev,state,eq]) q (q+b+C 1)
    (fun i => by have z := hq i; rw [size_num] at z; omega)
    (by
      intro i j le
      have z := hq i
      have ub := bound i (n i-j) (by omega)
      rw [size_num] at z
      simp only [state,size_cell,size_num,eval_add,eval_C]
      omega)
  exact c.congr (fun i => by simp [state])

theorem Poly.numSub {I : Type} {x : I → Data} {m : I → Nat} {n : I → Nat} (h : Poly x (fun i => num (n i))) (k : Poly x (fun i => num (m i))) :
    Poly x (fun i => num (n i - m i)) := by
  obtain ⟨q,hq⟩ := h.length_bound
  refine countLoop x m (fun i j => num (n i - j)) k h ?_ q ?_
  · have z := Poly.id (fun u : Tick m => num (n u.1 - u.2.val))
    exact z.pred.congr (fun u => by rw [Nat.sub_sub])
  · intro i j _
    have z := hq i
    rw [size_num] at z ⊢
    omega

theorem Poly.numLe {I : Type} {x : I → Data} {m : I → Nat} {n : I → Nat} (h : Poly x (fun i => num (n i))) (k : Poly x (fun i => num (m i))) :
    Poly x (fun i => .bit (decide (n i ≤ m i))) := by
  apply (h.numSub k).cellTest.not.congr
  intro i
  by_cases le : n i ≤ m i
  · rw [Nat.sub_eq_zero_of_le le,decide_eq_true le]; rfl
  · rw [decide_eq_false le]
    cases e : n i - m i with
    | zero => omega
    | succ => rfl

theorem Poly.numEq {I : Type} {x : I → Data} {m : I → Nat} {n : I → Nat} (h : Poly x (fun i => num (n i))) (k : Poly x (fun i => num (m i))) :
    Poly x (fun i => .bit (decide (n i = m i))) := by
  apply ((h.numLe k).and (k.numLe h)).congr
  intro i
  congr 1
  rw [Bool.eq_iff_iff]
  simp [le_antisymm_iff]

theorem Poly.length {I : Type} {x : I → Data} {A : I → Type} {l : ∀ i, List (A i)} {e : ∀ i, A i → Data}
    (h : Poly x (fun i => pack (e i) (l i))) :
    Poly x (fun i => num (l i).length) := by
  obtain ⟨q,hq⟩ := h.length_bound
  let acc (i : I) (p : List (A i)) := num p.length
  refine scanList x l e acc h (Poly.const x (num 0)) ?_ (C 2*q+C 1) ?_
  · have y := Poly.id (stage l e acc)
    unfold stage acc at y
    exact y.snd.succ.congr (fun c => by simp [acc])
  · intro i p r eq
    have le := (pack_len (e i) (l i)).trans (hq i)
    rw [eq,List.length_append] at le
    simp only [acc,size_num,eval_add,eval_mul,eval_C]
    omega

theorem pack_map {α β : Type} (e : β → Data) (f : α → β) (xs : List α) :
    pack e (xs.map f) = pack (fun v => e (f v)) xs := by
  induction xs <;> simp_all [pack]

def index {k : Nat} (v : Fin k) := num v.val

theorem pack_finRange (k : Nat) :
    pack index (List.finRange k) = pack num (List.range k) := by
  have eq : (List.finRange k).map Fin.val = List.range k := by
    apply List.ext_getElem <;> simp
  rw [← eq,pack_map]
  rfl

theorem Poly.finRange {I : Type} {x : I → Data} {n : I → Nat} (h : Poly x (fun i => num (n i))) :
    Poly x (fun i => pack index (List.finRange (n i))) := by
  obtain ⟨q,hq⟩ := h.length_bound
  let acc (_ : I) (j : Nat) := Data.cell (num j) (pack num (List.range j).reverse)
  have c := countLoop x n acc h (Poly.const x (.cell (num 0) (.bit false))) (by
    have z := Poly.id (fun u : Tick n => acc u.1 u.2.val)
    unfold acc at z
    exact (z.fst.succ.pair (z.fst.pair z.snd)).congr (fun u => by
      simp [acc,List.range_succ,List.reverse_append,pack])) (q+q*(q+C 1)+C 2) (by
      intro i j le
      have t := hq i
      rw [size_num] at t
      have r := pack_bound num (List.range j) (q.eval (x i).size)
        (by intro v m; rw [List.mem_range] at m; rw [size_num]; omega)
      rw [List.length_range] at r
      have mul := Nat.mul_le_mul_right (q.eval (x i).size+1) (show j ≤ q.eval (x i).size by omega)
      simp only [acc,size_cell,pack_reverse,eval_add,eval_mul,eval_C,size_num]
      omega)
  unfold acc at c
  exact (Poly.reverse (l := fun i => (List.range (n i)).reverse) (e := fun _ => num)
    c.snd).congr (fun i => by simp [pack_finRange])

end DolloMachine

-- SetOps

namespace DolloMachine
open Polynomial DolloClosure

def elements {n : Nat} (s : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun a => decide (a ∈ s)

def encSet {n : Nat} (s : Finset (Fin n)) := pack index (elements s)
def encFamily {n : Nat} (s : Sets (Fin n)) := pack encSet s

@[simp] theorem elements_mem {n : Nat} (s : Finset (Fin n)) (v : Fin n) :
    v ∈ elements s ↔ v ∈ s := by simp [elements]

theorem encSet_bound {n : Nat} (s : Finset (Fin n)) :
    (encSet s).size ≤ n*(2*n+2)+1 := by
  have b := pack_bound index (List.finRange n) (2*n+1)
    (by intro a _; simp only [index,size_num]; omega)
  rw [List.length_finRange] at b
  exact (pack_filter index _ _).trans b

theorem Poly.context {I : Type} {x : I → Data} {y : I → Data} {A : I → Type} (p : Poly x y) (l : ∀ i, List (A i)) (e : ∀ i, A i → Data) :
    Poly (atEntry x l e) (fun u => y u.i) := by
  have z := Poly.id (atEntry x l e)
  unfold atEntry at z
  exact z.fst.trans (p.reindex Entry.i)

theorem Poly.value {I : Type} {A : I → Type} (x : I → Data) (l : ∀ i, List (A i)) (e : ∀ i, A i → Data) :
    Poly (atEntry x l e) (fun u => e u.i u.val) := by
  have z := Poly.id (atEntry x l e)
  unfold atEntry at z
  exact z.snd

theorem Poly.memSet {I : Type} {x : I → Data} {n : I → Nat} {s : ∀ i, Finset (Fin (n i))} {k : ∀ i, Fin (n i)} (h : Poly x (fun i => encSet (s i))) (p : Poly x (fun i => index (k i))) :
    Poly x (fun i => .bit (decide (k i ∈ s i))) := by
  let L i := elements (s i)
  let E (i : I) := @index (n i)
  have q := p.context L E
  have v := Poly.value x L E
  unfold E index at v q
  have f := Poly.any (l := L) (e := E) (test := fun i a => decide (a.val = (k i).val))
    h (v.numEq q)
  apply f.congr
  intro i
  congr 1
  rw [Bool.eq_iff_iff]
  simp [L,← Fin.ext_iff]

theorem Poly.subset {I : Type} {x : I → Data} {n : I → Nat} {s : ∀ i, Finset (Fin (n i))} {t : ∀ i, Finset (Fin (n i))} (h : Poly x (fun i => encSet (s i))) (p : Poly x (fun i => encSet (t i))) :
    Poly x (fun i => .bit (decide (s i ⊆ t i))) := by
  let L i := elements (s i)
  let E (i : I) := @index (n i)
  have f := Poly.all (l := L) (e := E) (test := fun i a => decide (a ∈ t i)) h
    ((p.context L E).memSet (Poly.value x L E))
  apply f.congr
  intro i
  congr 1
  rw [Bool.eq_iff_iff]
  simp [L,Finset.subset_iff]

theorem Poly.disjoint {I : Type} {x : I → Data} {n : I → Nat} {s : ∀ i, Finset (Fin (n i))} {t : ∀ i, Finset (Fin (n i))} (h : Poly x (fun i => encSet (s i))) (p : Poly x (fun i => encSet (t i))) :
    Poly x (fun i => .bit (decide (Disjoint (s i) (t i)))) := by
  let L i := elements (s i)
  let E (i : I) := @index (n i)
  have f := Poly.all (l := L) (e := E) (test := fun i a => !(decide (a ∈ t i))) h
    ((p.context L E).memSet (Poly.value x L E)).not
  apply f.congr
  intro i
  congr 1
  rw [Bool.eq_iff_iff]
  simp [L,Finset.disjoint_left]

theorem Poly.setEq {I : Type} {x : I → Data} {n : I → Nat} {s : ∀ i, Finset (Fin (n i))} {t : ∀ i, Finset (Fin (n i))} (h : Poly x (fun i => encSet (s i))) (p : Poly x (fun i => encSet (t i))) :
    Poly x (fun i => .bit (decide (s i = t i))) := by
  apply ((h.subset p).and (p.subset h)).congr
  intro i
  congr 1
  rw [Bool.eq_iff_iff]
  simp [Finset.Subset.antisymm_iff]

theorem Poly.nest {I : Type} {x : I → Data} {n : I → Nat} {s : ∀ i, Finset (Fin (n i))} {t : ∀ i, Finset (Fin (n i))} (h : Poly x (fun i => encSet (s i))) (p : Poly x (fun i => encSet (t i))) :
    Poly x (fun i => .bit (nestTest (s i) (t i))) := by
  apply ((h.subset p).or ((p.subset h).or (h.disjoint p))).congr
  intro i
  congr 1
  rw [Bool.eq_iff_iff]
  simp [nestTest]

theorem Poly.union {I : Type} {x : I → Data} {n : I → Nat} {s : ∀ i, Finset (Fin (n i))} {t : ∀ i, Finset (Fin (n i))} (r : Poly x (fun i => num (n i))) (h : Poly x (fun i => encSet (s i)))
    (p : Poly x (fun i => encSet (t i))) :
    Poly x (fun i => encSet (s i ∪ t i)) := by
  let L i := List.finRange (n i)
  let E (i : I) := @index (n i)
  have v := Poly.value x L E
  refine Poly.filter (l := L) (e := E) (test := fun i a => decide (a ∈ s i ∪ t i))
    r.finRange ?_
  apply (((h.context L E).memSet v).or ((p.context L E).memSet v)).congr
  intro i
  simp

theorem Poly.diff {I : Type} {x : I → Data} {n : I → Nat} {s : ∀ i, Finset (Fin (n i))} {t : ∀ i, Finset (Fin (n i))} (r : Poly x (fun i => num (n i))) (h : Poly x (fun i => encSet (s i)))
    (p : Poly x (fun i => encSet (t i))) :
    Poly x (fun i => encSet (s i \ t i)) := by
  let L i := List.finRange (n i)
  let E (i : I) := @index (n i)
  have v := Poly.value x L E
  refine Poly.filter (l := L) (e := E) (test := fun i a => decide (a ∈ s i \ t i))
    r.finRange ?_
  apply (((h.context L E).memSet v).and ((p.context L E).memSet v).not).congr
  intro i
  simp

end DolloMachine

-- Search

namespace DolloMachine
open Polynomial DolloClosure

def opt {α : Type} (d : α → Data) : Option α → Data
  | none => .bit false
  | some a => .cell (.bit true) (d a)

theorem Poly.scanFirst {I : Type} {x : I → Data} {A : I → Type} {B : I → Type} {l : ∀ i, List (A i)} {e : ∀ i, A i → Data} {d : ∀ i, B i → Data} {f : ∀ i, A i → Option (B i)} (h : Poly x (fun i => pack (e i) (l i)))
    (test : Poly (atEntry x l e) (fun u => opt (d u.i) (f u.i u.val))) :
    Poly x (fun i => opt (d i) (scan (f i) (l i))) := by
  let res (i : I) (a : A i) := opt (d i) (f i a)
  let rev (i : I) := (l i).reverse
  let acc (i : I) (p : List (A i)) := opt (d i) (scan (f i) p.reverse)
  have values := Poly.map (d := res) h test
  obtain ⟨b,hb⟩ := h.each test
  have z := scanList x rev res acc values.reverse (Poly.const x (.bit false)) (by
    have v := Poly.id (stage rev res acc)
    unfold stage at v
    apply (v.fst.fst.cellTest.ite v.fst.fst v.snd).congr
    intro c
    simp only [acc,res,List.reverse_append,List.reverse_singleton,List.singleton_append,scan]
    cases f c.index c.head <;> rfl) (b+C 1) (by
      intro i p q eq
      rw [eval_add,eval_C]
      unfold acc
      cases k : scan (f i) p.reverse with
      | none => simp [opt]
      | some a =>
        obtain ⟨v,hv,hf⟩ := scan_some k
        have mem : v ∈ l i := by
          have hh : v ∈ rev i := by
            rw [eq]
            exact List.mem_append_left _ (List.mem_reverse.mp hv)
          exact List.mem_reverse.mp hh
        have ub : (opt (d i) (f i v)).size ≤ b.eval (x i).size := hb ⟨i,v,mem⟩
        rw [hf] at ub
        omega)
  exact z.congr (fun i => by simp [acc,rev])

theorem scan_append {α β : Type} (g : α → Option β) (p q : List α) :
    scan g (p++q) = match scan g p with
      | none => scan g q
      | some a => some a := by
  induction p with
  | nil => rfl
  | cons h t ih => cases eq : g h <;> simp [scan,eq,ih]

theorem scan_map {α β γ : Type} (f : β → Option γ) (g : α → β) (p : List α) :
    scan f (p.map g) = scan (fun a => f (g a)) p := by
  induction p with
  | nil => rfl
  | cons h t ih => simp [scan,ih]

theorem scan_pairs {α β : Type} (f : Finset α × Finset α → Option β)
    (l r : Sets α) :
    scan f (pairs l r) = scan (fun a => scan (fun b => f (a,b)) r) l := by
  unfold pairs
  induction l with
  | nil => rfl
  | cons h t ih =>
    rw [List.flatMap_cons,scan_append,scan_map,ih,scan]
    cases scan (fun b => f (h,b)) r <;> rfl

def encPair {n : Nat} (p : Finset (Fin n) × Finset (Fin n)) :=
  Data.cell (encSet p.1) (encSet p.2)

theorem Poly.scanPairs {I : Type} {x : I → Data} {B : I → Type} {d : ∀ i, B i → Data} {n : I → Nat} {u : ∀ i, Sets (Fin (n i))} {v : ∀ i, Sets (Fin (n i))} {g : ∀ i, Finset (Fin (n i)) × Finset (Fin (n i)) → Option (B i)}
    (h : Poly x (fun i => encFamily (u i))) (k : Poly x (fun i => encFamily (v i)))
    (test : Poly (fun p : Entry (fun i => pairs (u i) (v i)) =>
        .cell (x p.i) (encPair p.val))
      (fun p => opt (d p.i) (g p.i p.val))) :
    Poly x (fun i => opt (d i) (scan (g i) (pairs (u i) (v i)))) := by
  let E (i : I) := @encSet (n i)
  let V (a : Entry u) := v a.i
  let E' (a : Entry u) := E a.i
  let ctx := atEntry x u E
  let args (b : Entry V) : Entry (fun i => pairs (u i) (v i)) :=
    ⟨b.i.i,(b.i.val,b.val),pair_mem.mpr ⟨b.i.mem,b.mem⟩⟩
  have p := Poly.id (atEntry ctx V E')
  unfold atEntry ctx at p
  have body := (p.fst.fst.pair (p.fst.snd.pair p.snd)).trans (test.reindex args)
  have inner := Poly.scanFirst (l := V) (e := E') (d := fun a => d a.i)
    (f := fun a b => g a.i (a.val,b)) (k.context u E) body
  have outer := Poly.scanFirst (l := u) (e := E) (d := d)
    (f := fun i a => scan (fun b => g i (a,b)) (v i)) h inner
  exact outer.congr (fun i => by rw [scan_pairs])

end DolloMachine

-- Tests

namespace DolloMachine
open Polynomial DolloClosure

theorem Poly.memFamily {I : Type} {x : I → Data} {n : I → Nat} {l : ∀ i, Sets (Fin (n i))} {s : ∀ i, Finset (Fin (n i))} (h : Poly x (fun i => encFamily (l i)))
    (k : Poly x (fun i => encSet (s i))) :
    Poly x (fun i => .bit (decide (s i ∈ l i))) := by
  let E (i : I) := @encSet (n i)
  have z := Poly.any (l := l) (e := E) (test := fun i a => decide (a = s i))
    h ((Poly.value x l E).setEq (k.context l E))
  apply z.congr
  intro i
  congr 1
  rw [Bool.eq_iff_iff]
  simp

theorem Poly.lam {I : Type} {x : I → Data} {n : I → Nat} {l : ∀ i, Sets (Fin (n i))} (h : Poly x (fun i => encFamily (l i))) :
    Poly x (fun i => .bit (lamTest (l i))) := by
  let E (i : I) := @encSet (n i)
  let L (a : Entry l) := l a.i
  let E' (a : Entry l) := E a.i
  have a := Poly.value x l E
  have b := Poly.value (atEntry x l E) L E'
  have k := Poly.all (l := L) (e := E') (test := fun a => nestTest a.val)
    (h.context l E) ((a.context L E').nest b)
  exact Poly.all (l := l) (e := E) (test := fun i a => (l i).all (nestTest a)) h k

theorem Poly.fits {I : Type} {x : I → Data} {n : I → Nat} {l : ∀ i, Sets (Fin (n i))} {cols : ∀ i, Sets (Fin (n i))} (r : Poly x (fun i => num (n i))) (h : Poly x (fun i => encFamily (l i)))
    (k : Poly x (fun i => encFamily (cols i))) :
    Poly x (fun i => .bit (fitsTest (l i) (cols i))) := by
  let E (i : I) := @encSet (n i)
  let L (a : Entry cols) := l a.i
  let F (a : Entry cols) := E a.i
  let M (a : Entry L) := L a.i
  let G (a : Entry L) := F a.i
  let xs := atEntry x cols E
  let xg := atEntry xs L F
  have gain := (Poly.value xs L F).context M G
  have loss := Poly.value xg M G
  have supp := ((Poly.value x cols E).context L F).context M G
  have rn := ((r.context cols E).context L F).context M G
  refine Poly.all (l := cols) (e := E) (test := fun i s => (l i).any
    (fun g => (l i).any (fun b => decide (b ⊆ g ∧ s = g \ b)))) k ?_
  refine Poly.any (l := L) (e := F) (test := fun s g => (L s).any
    (fun b => decide (b ⊆ g ∧ s.val = g \ b))) (h.context cols E) ?_
  refine Poly.any (l := M) (e := G)
    (test := fun g b => decide (b ⊆ g.val ∧ g.i.val = g.val \ b))
    ((h.context cols E).context L F) ?_
  apply ((loss.subset gain).and (supp.setEq (rn.diff gain loss))).congr
  intro i
  simp

theorem Poly.demand {I : Type} {x : I → Data} {n : I → Nat} {l : ∀ i, Sets (Fin (n i))} {p : ∀ i, Finset (Fin (n i)) × Finset (Fin (n i))} (r : Poly x (fun i => num (n i))) (h : Poly x (fun i => encFamily (l i)))
    (v : Poly x (fun i => encPair (p i))) :
    Poly x (fun i => opt encPair (DolloClosure.demand (l i) (p i))) := by
  unfold encPair at v
  have a := v.fst
  have b := v.snd
  have both := (h.memFamily (r.union a b)).and (h.memFamily (r.diff a b))
  have no := Poly.const x (.bit false)
  have yes := (Poly.const x (.bit true)).pair v
  apply ((a.nest b).ite no (both.ite no yes)).congr
  intro i
  by_cases k : nestTest (p i).1 (p i).2 = true
  · simp [DolloClosure.demand,k,opt]
  · by_cases u : (p i).1 ∪ (p i).2 ∈ l i ∧ (p i).1 \ (p i).2 ∈ l i
    · simp [DolloClosure.demand,k,u,opt]
    · simp [DolloClosure.demand,k,u,opt,encPair]

theorem Poly.missing {I : Type} {x : I → Data} {n : I → Nat} {l : ∀ i, Sets (Fin (n i))} {cols : ∀ i, Sets (Fin (n i))} (r : Poly x (fun i => num (n i))) (h : Poly x (fun i => encFamily (l i)))
    (k : Poly x (fun i => encFamily (cols i))) :
    Poly x (fun i => opt encPair (DolloClosure.missing (l i) (cols i))) := by
  let P i := pairs (l i) (cols i)
  let D (i : I) := @encPair (n i)
  refine Poly.scanPairs (u := l) (v := cols) (d := D) (g := fun i => DolloClosure.demand (l i))
    h k ?_
  exact (r.context P D).demand (h.context P D) (Poly.value x P D)

theorem Poly.start {I : Type} {x : I → Data} {n : I → Nat} (r : Poly x (fun i => num (n i))) :
    Poly x (fun i => encFamily (DolloClosure.start (List.finRange (n i)))) := by
  let L i := List.finRange (n i)
  let E (i : I) := @index (n i)
  have top : Poly x (fun i => encSet (Finset.univ : Finset (Fin (n i)))) := by
    exact r.finRange.congr (fun i => by simp [encSet,elements])
  have bot : Poly x (fun i => encSet (∅ : Finset (Fin (n i)))) := by
    exact (Poly.const x (.bit false)).congr (fun i => by simp [encSet,elements,pack])
  have a := Poly.value x L E
  let M (u : Entry L) := L u.i
  let F (u : Entry L) := E u.i
  have single : Poly (atEntry x L E) (fun u => encSet {u.val}) := by
    refine Poly.filter (l := M) (e := F) (test := fun u b => decide (b ∈ ({u.val} : Finset _)))
      (r.finRange.context L E) ?_
    have b := Poly.value (atEntry x L E) M F
    have c := a.context M F
    unfold F E index at b c
    apply (b.numEq c).congr
    intro i
    simp [← Fin.ext_iff]
  have tail := Poly.map (l := L) (e := E) (d := fun _ a => encSet {a}) r.finRange single
  apply (top.pair (bot.pair tail)).congr
  intro i
  simp only [encFamily,DolloClosure.start,pack,pack_map,L]

end DolloMachine

-- Repeat
namespace DolloMachine
open Polynomial

theorem Poly.cover {I : Type} {J : Type} {x : I → Data} {y : I → Data} {v : J → Data} {w : J → Data} (h : Poly x y) (sub : ∀ j, ∃ i, v j = x i ∧ w j = y i) :
    Poly v w := by
  obtain ⟨p,b,hp⟩ := h
  refine ⟨p,b,?_⟩
  intro j
  obtain ⟨i,a,c⟩ := sub j
  rw [a,c]
  exact hp i

def extend {I : Type} {A : I → Type} (x : I → Data) (e : ∀ i, A i → Data) (u : Sigma A) :=
  Data.cell (x u.1) (e u.1 u.2)

theorem Poly.outer {I : Type} {x : I → Data} {y : I → Data} {A : I → Type} (h : Poly x y) (e : ∀ i, A i → Data) :
    Poly (extend x e) (fun u => y u.1) := by
  have z := Poly.id (extend x e)
  unfold extend at z
  exact z.fst.trans (h.reindex Sigma.fst)

theorem Poly.inner {I : Type} {A : I → Type} (x : I → Data) (e : ∀ i, A i → Data) :
    Poly (extend x e) (fun u => e u.1 u.2) := by
  have z := Poly.id (extend x e)
  unfold extend at z
  exact z.snd

def onOpt {α : Type} (z : Data) (f : α → Data) : Option α → Data
  | none => z
  | some a => f a

theorem Poly.matchOpt {I : Type} {x : I → Data} {y : I → Data} {A : I → Type} {e : ∀ i, A i → Data} {t : ∀ i, Option (A i)} {f : ∀ i, A i → Data}
    (h : Poly x (fun i => opt (e i) (t i))) (z : Poly x y)
    (k : Poly (extend x e) (fun u => f u.1 u.2)) :
    Poly x (fun i => onOpt (y i) (f i) (t i)) := by
  apply h.cellTest.byCases
  · let H (u : Sigma A) := Data.cell (x u.1) (opt (e u.1) (some u.2))
    have p := Poly.id H
    unfold H at p
    simp only [opt] at p
    have b := (p.fst.pair p.snd.snd).trans k
    apply (((Poly.id x).pair h).reindex Subtype.val).trans
    apply b.cover
    intro j
    have eq := j.property
    cases ht : t j.val with
    | none => rw [ht] at eq; cases eq
    | some a => exact ⟨⟨j.val,a⟩,rfl,rfl⟩
  · apply (z.reindex Subtype.val).congr
    intro j
    have eq := j.property
    cases ht : t j.val with
    | none => rfl
    | some a => rw [ht] at eq; cases eq

def active {α : Type} {β : Type} : Sum β α → Bool
  | .inl _ => false
  | .inr _ => true

def content {α : Type} {β : Type} (d : β → Data) (e : α → Data) : Sum β α → Data
  | .inl b => d b
  | .inr a => e a

def markedState {α : Type} {β : Type} (d : β → Data) (e : α → Data) (s : Sum β α) : Data :=
  .cell (.bit (active s)) (content d e s)

def advance {α : Type} {β : Type} (f : α → Sum β α) : Sum β α → Sum β α
  | .inl b => .inl b
  | .inr a => f a

def resultOf {α : Type} {β : Type} (z : β) : Sum β α → β
  | .inl b => b
  | .inr _ => z

def traceN {α : Type} {β : Type} (f : α → Sum β α) (s : Sum β α) : Nat → Sum β α
  | 0 => s
  | j+1 => advance f (traceN f s j)

theorem trace_more {α : Type} {β : Type} (f : α → Sum β α) (s : Sum β α) (k : Nat) :
    traceN f s (k+1) = traceN f (advance f s) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (advance f) ih

@[simp] theorem trace_done {α : Type} {β : Type} (f : α → Sum β α) (b : β) (k : Nat) :
    traceN f (.inl b) k = .inl b := by
  induction k <;> simp_all [traceN,advance]

def runN {α : Type} {β : Type} (f : α → Sum β α) (z : β) (k : Nat) (a : α) :=
  resultOf z (traceN f (.inr a) k)

theorem run_more {α : Type} {β : Type} (f : α → Sum β α) (z : β) (k : Nat) (a : α) :
    runN f z (k+1) a = match f a with
      | .inl b => b
      | .inr t => runN f z k t := by
  unfold runN
  rw [trace_more,advance]
  cases f a <;> simp [resultOf]

theorem Poly.advance {I : Type} {x : I → Data} {A : I → Type} {B : I → Type} {e : ∀ i, A i → Data} {d : ∀ i, B i → Data} {f : ∀ i, A i → Sum (B i) (A i)} {t : ∀ i, Sum (B i) (A i)}
    (h : Poly (extend x e) (fun u => markedState (d u.1) (e u.1) (f u.1 u.2))) :
    Poly (fun i => .cell (x i) (markedState (d i) (e i) (t i)))
      (fun i => markedState (d i) (e i) (DolloMachine.advance (f i) (t i))) := by
  have z := Poly.id (fun i => Data.cell (x i) (markedState (d i) (e i) (t i)))
  unfold markedState at z
  apply z.snd.fst.byCases
  · apply ((z.fst.pair z.snd.snd).reindex Subtype.val).trans
    apply h.cover
    intro j
    have eq := j.property
    cases ht : t j.val with
    | inl a => rw [ht] at eq; cases eq
    | inr a => exact ⟨⟨j.val,a⟩,rfl,rfl⟩
  · apply (z.snd.reindex Subtype.val).congr
    intro j
    have eq := j.property
    cases ht : t j.val with
    | inl a => rfl
    | inr a => rw [ht] at eq; cases eq

theorem Poly.runN {I : Type} {x : I → Data} {A : I → Type} {B : I → Type} {e : ∀ i, A i → Data} {d : ∀ i, B i → Data} {f : ∀ i, A i → Sum (B i) (A i)} {k : I → Nat} {a : ∀ i, A i} {z : ∀ i, B i}
    (fuel : Poly x (fun i => num (k i)))
    (init : Poly x (fun i => e i (a i)))
    (fallback : Poly x (fun i => d i (z i)))
    (step : Poly (extend x e) (fun u => markedState (d u.1) (e u.1) (f u.1 u.2)))
    (b : Bound) (growth : ∀ i s,
      (content (d i) (e i) (f i s)).size ≤ (e i s).size + b.eval (x i).size) :
    Poly x (fun i => d i (DolloMachine.runN (f i) (z i) (k i) (a i))) := by
  let states (i : I) := traceN (f i) (.inr (a i))
  let val (i : I) (j : Nat) := markedState (d i) (e i) (states i j)
  let acc (i : I) (j : Nat) := Data.cell (x i) (val i j)
  have step' : Poly (fun u : Tick k => acc u.1 u.2.val)
      (fun u => acc u.1 (u.2.val+1)) := by
    let t (u : Tick k) := states u.1 u.2.val
    have p := Poly.id (fun u : Tick k => acc u.1 u.2.val)
    unfold acc at p
    have sub := step.reindex (fun u : (u : Tick k) × A u.1 => (⟨u.1.1,u.2⟩ : Sigma A))
    exact p.fst.pair (Poly.advance (x := fun u : Tick k => x u.1) (t := t)
      (e := fun u => e u.1) (d := fun u => d u.1) (f := fun u => f u.1) sub)
  obtain ⟨m,hm⟩ := init.length_bound
  obtain ⟨q,hq⟩ := fuel.length_bound
  have bound (i : I) (j : Nat) :
      (content (d i) (e i) (states i j)).size ≤ m.eval (x i).size + j*b.eval (x i).size := by
    induction j with
    | zero => simpa [states,traceN,content] using hm i
    | succ j ih =>
      change (content _ _ (DolloMachine.advance (f i) (states i j))).size ≤ _
      rw [Nat.succ_mul]
      cases eq : states i j with
      | inl a => rw [eq] at ih; exact ih.trans (by omega)
      | inr s =>
        rw [eq,content] at ih
        exact (growth i s).trans (by omega)
  have p := countLoop x k acc fuel
    ((Poly.id x).pair ((Poly.const x (.bit true)).pair init))
    step' (X+m+q*b+C 3) (by
      intro i j le
      have l := hq i
      rw [size_num] at l
      have mul := Nat.mul_le_mul_right (b.eval (x i).size) (show j ≤ q.eval (x i).size by omega)
      have ub := bound i j
      simp only [acc,val,markedState,size_cell,size_bit,eval_add,eval_mul,eval_X,eval_C]
      omega)
  unfold acc val markedState at p
  apply (p.snd.fst.ite fallback p.snd.snd).congr
  intro i
  change _ = d i (resultOf (z i) (states i (k i)))
  cases states i (k i) <;> rfl

end DolloMachine

-- Fuel
namespace DolloMachine
open Polynomial DolloClosure

theorem Poly.num_bound {I : Type} {x : I → Data} {n : I → Nat} (h : Poly x (fun i => num (n i))) :
    ∃ b : Bound, ∀ i, n i ≤ b.eval (x i).size := by
  obtain ⟨q,hq⟩ := h.length_bound
  refine ⟨q,fun i => ?_⟩
  have t := hq i
  rw [size_num] at t
  omega

theorem Poly.numAdd {I : Type} {x : I → Data} {n : I → Nat} {m : I → Nat} (h : Poly x (fun i => num (n i))) (k : Poly x (fun i => num (m i))) :
    Poly x (fun i => num (n i + m i)) := by
  obtain ⟨q,hq⟩ := h.num_bound
  obtain ⟨p,hp⟩ := k.num_bound
  refine countLoop x m (fun i j => num (n i + j)) k h ?_ (C 2*(q+p)+C 1) ?_
  · exact (Poly.id (fun u : Tick m => num (n u.1 + u.2.val))).succ
  · intro i j le
    have a := hq i
    have b := hp i
    simp only [size_num,eval_add,eval_mul,eval_C]
    omega

theorem Poly.numMul {I : Type} {x : I → Data} {n : I → Nat} {m : I → Nat} (h : Poly x (fun i => num (n i))) (k : Poly x (fun i => num (m i))) :
    Poly x (fun i => num (n i * m i)) := by
  obtain ⟨q,hq⟩ := h.num_bound
  obtain ⟨p,hp⟩ := k.num_bound
  let acc (i : I) (j : Nat) := Data.cell (num (n i)) (num (n i*j))
  have out := countLoop x m acc k
    (h.pair ((Poly.const x (num 0)).congr (fun i => by rw [Nat.mul_zero]))) (by
      have z := Poly.id (fun u : Tick m => acc u.1 u.2.val)
      unfold acc at z
      exact (z.fst.pair (z.snd.numAdd z.fst)).congr (fun u => by simp [acc,Nat.mul_succ]))
    (C 2*(q+q*p)+C 3) (by
      intro i j le
      have a := hq i
      have b := Nat.mul_le_mul a (le.trans (hp i))
      simp only [acc,size_cell,size_num,eval_add,eval_mul,eval_C]
      omega)
  exact out.snd

def gas (n : Nat) := cap (Fin n) + 1

theorem Poly.gas {I : Type} {x : I → Data} {n : I → Nat} (h : Poly x (fun i => num (n i))) :
    Poly x (fun i => num (DolloMachine.gas (n i))) :=
  (h.numMul h).succ.succ.congr (fun i => by simp [DolloMachine.gas,cap])

def extra (n : Nat) := n*(2*n+2)+2

theorem Poly.extra_bound {I : Type} {x : I → Data} {n : I → Nat} (h : Poly x (fun i => num (n i))) :
    ∃ b : Bound, ∀ i, extra (n i) ≤ b.eval (x i).size := by
  obtain ⟨q,hq⟩ := h.num_bound
  refine ⟨q*(C 2*q+C 2)+C 2,?_⟩
  intro i
  have t := hq i
  simp only [extra,eval_add,eval_C,eval_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul t (by omega)) _

theorem add_bound {n : Nat} (s : Finset (Fin n)) (l : Sets (Fin n)) :
    (encFamily (s::l)).size ≤ (encFamily l).size + extra n := by
  have a := encSet_bound s
  unfold encFamily extra
  rw [pack,size_cell]
  omega

theorem family_positive {n : Nat} (l : Sets (Fin n)) : 0 < (encFamily l).size :=
  pack_positive _ _

end DolloMachine

-- Closing

namespace DolloMachine
open Polynomial DolloClosure

def forced {n : Nat} (l : Sets (Fin n)) (p : Finset (Fin n) × Finset (Fin n)) :=
  (p.1 \ p.2) :: (p.1 ∪ p.2) :: l

def closeStep {n : Nat} (cols l : Sets (Fin n)) : Option (Sets (Fin n)) ⊕ Sets (Fin n) :=
  if lamTest l then
    match missing l cols with
    | none => .inl (some l)
    | some p => .inr (forced l p)
  else .inl none

theorem close_eq {n : Nat} (cols l : Sets (Fin n)) (k : Nat) :
    runN (closeStep cols) none k l = closeLoop cols k l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [run_more,closeLoop,closeStep]
    cases h : lamTest l with
    | false => rfl
    | true =>
      cases eq : missing l cols with
      | none => rfl
      | some p => exact ih (forced l p)

theorem forced_bound {n : Nat} (l : Sets (Fin n)) (p : Finset (Fin n) × Finset (Fin n)) :
    (encFamily (forced l p)).size ≤ (encFamily l).size + 2*extra n := by
  apply (add_bound _ _).trans
  have ub := add_bound (p.1 ∪ p.2) l
  omega

theorem close_step_bound {n : Nat} (cols l : Sets (Fin n)) :
    (content (opt encFamily) encFamily (closeStep cols l)).size ≤
      (encFamily l).size + (2*extra n+2) := by
  unfold closeStep
  cases h : lamTest l with
  | false => simp [content,opt]; omega
  | true =>
    cases eq : missing l cols with
    | none => simp [content,opt]; omega
    | some p => exact (forced_bound l p).trans (by omega)

theorem close_size {n : Nat} (cols l w : Sets (Fin n)) (k : Nat)
    (eq : closeLoop cols k l = some w) :
    (encFamily w).size ≤ (encFamily l).size + k*(2*extra n) := by
  induction k generalizing l with
  | zero => cases eq
  | succ k ih =>
    rw [closeLoop] at eq
    split at eq
    · cases m : missing l cols with
      | none =>
        rw [m] at eq
        have e : l = w := Option.some.inj eq
        rw [e]
        omega
      | some p =>
        rw [m] at eq
        have u := ih (forced l p) eq
        have v := forced_bound l p
        rw [Nat.succ_mul]
        omega
    · cases eq

section

theorem Poly.forced {I : Type} {x : I → Data} {N : I → Nat} {l : ∀ i, Sets (Fin (N i))} {p : ∀ i, Finset (Fin (N i)) × Finset (Fin (N i))} (r : Poly x (fun i => num (N i))) (h : Poly x (fun i => encFamily (l i)))
    (k : Poly x (fun i => encPair (p i))) :
    Poly x (fun i => encFamily (DolloMachine.forced (l i) (p i))) := by
  unfold encPair at k
  exact (r.diff k.fst k.snd).pair ((r.union k.fst k.snd).pair h)

theorem Poly.closeStep {I : Type} {x : I → Data} {N : I → Nat} {l : ∀ i, Sets (Fin (N i))} {cols : ∀ i, Sets (Fin (N i))} (r : Poly x (fun i => num (N i))) (h : Poly x (fun i => encFamily (l i)))
    (k : Poly x (fun i => encFamily (cols i))) :
    Poly x (fun i => markedState (opt encFamily) encFamily
      (DolloMachine.closeStep (cols i) (l i))) := by
  let D (i : I) := @encPair (N i)
  let f (i : I) (p : Finset (Fin (N i)) × Finset (Fin (N i))) :=
    Data.cell (.bit true) (encFamily (DolloMachine.forced (l i) p))
  have yes := (Poly.const x (.bit false)).pair ((Poly.const x (.bit true)).pair h)
  have no := Poly.const x (.cell (.bit false) (.bit false))
  have add := (Poly.const (extend x D) (.bit true)).pair
    ((r.outer D).forced (h.outer D) (Poly.inner x D))
  have choose := Poly.matchOpt (e := D) (f := f) (r.missing h k) yes add
  apply (h.lam.ite choose no).congr
  intro i
  unfold DolloMachine.closeStep
  cases lamTest (l i) <;> cases DolloClosure.missing (l i) (cols i) <;> rfl

theorem Poly.close {I : Type} {x : I → Data} {N : I → Nat} {l : ∀ i, Sets (Fin (N i))} {cols : ∀ i, Sets (Fin (N i))} (r : Poly x (fun i => num (N i))) (k : Poly x (fun i => encFamily (cols i)))
    (h : Poly x (fun i => encFamily (l i))) :
    Poly x (fun i => opt encFamily (closeTest (cols i) (l i))) := by
  let E (i : I) := @encFamily (N i)
  obtain ⟨b,hb⟩ := r.extra_bound
  have p := Poly.runN (e := E) (d := fun i => opt (E i))
    (f := fun i => DolloMachine.closeStep (cols i)) (z := fun _ => none)
    r.gas h (Poly.const x (.bit false))
    ((r.outer E).closeStep (Poly.inner x E) (k.outer E)) (C 2*b+C 2)
    (by
      intro i s
      apply (close_step_bound (cols i) s).trans
      simp only [eval_add,eval_mul,eval_C,E]
      have t := hb i
      omega)
  exact p.congr (fun i => by rw [close_eq]; rfl)

theorem Poly.testPair {I : Type} {x : I → Data} {N : I → Nat} {l : ∀ i, Sets (Fin (N i))} {cols : ∀ i, Sets (Fin (N i))} {p : ∀ i, Finset (Fin (N i)) × Finset (Fin (N i))} (r : Poly x (fun i => num (N i))) (k : Poly x (fun i => encFamily (cols i)))
    (h : Poly x (fun i => encFamily (l i))) (v : Poly x (fun i => encPair (p i))) :
    Poly x (fun i => opt encFamily (DolloClosure.testPair (cols i) (l i) (p i))) := by
  unfold encPair at v
  have u := r.union v.fst v.snd
  have add : Poly x (fun i => encFamily (((p i).1 ∪ (p i).2) :: l i)) := u.pair h
  have test := (v.fst.disjoint v.snd).and (h.memFamily u).not
  apply (test.ite (r.close k add) (Poly.const x (.bit false))).congr
  intro i
  by_cases a : Disjoint (p i).1 (p i).2 ∧ (p i).1 ∪ (p i).2 ∉ l i <;>
    simp [DolloClosure.testPair,a,opt]

theorem Poly.tryPairs {I : Type} {x : I → Data} {N : I → Nat} {l : ∀ i, Sets (Fin (N i))} {cols : ∀ i, Sets (Fin (N i))} (r : Poly x (fun i => num (N i))) (k : Poly x (fun i => encFamily (cols i)))
    (h : Poly x (fun i => encFamily (l i))) :
    Poly x (fun i => opt encFamily (DolloClosure.tryPairs (cols i) (l i))) := by
  let P i := pairs (l i) (l i)
  let D (i : I) := @encPair (N i)
  refine Poly.scanPairs (u := l) (v := l) (d := fun _ => encFamily)
    (g := fun i => DolloClosure.testPair (cols i) (l i)) h h ?_
  exact (r.context P D).testPair (k.context P D) (h.context P D) (Poly.value x P D)

end
end DolloMachine

-- Recognition

namespace DolloMachine
open Polynomial DolloClosure

def solveStep {n : Nat} (cols l : Sets (Fin n)) : Bool ⊕ Sets (Fin n) :=
  if fitsTest l cols then .inl true
  else match tryPairs cols l with
    | none => .inl false
    | some k => .inr k

theorem solve_eq {n : Nat} (cols l : Sets (Fin n)) (k : Nat) :
    runN (solveStep cols) false k l = solveLoop cols k l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [run_more,solveLoop,solveStep]
    cases h : fitsTest l cols with
    | true => rfl
    | false =>
      cases eq : tryPairs cols l with
      | none => rfl
      | some w => exact ih w

theorem trial_bound {n : Nat} {cols l w : Sets (Fin n)} (h : tryPairs cols l = some w) :
    (encFamily w).size ≤ (encFamily l).size + (extra n + gas n*(2*extra n)) := by
  obtain ⟨⟨a,b⟩,_,eq⟩ := scan_some h
  unfold testPair at eq
  split at eq
  · have le := close_size cols ((a ∪ b) :: l) w (gas n) eq
    have add := add_bound (a ∪ b) l
    omega
  · cases eq

theorem solve_step_bound {n : Nat} (cols l : Sets (Fin n)) :
    (content Data.bit encFamily (solveStep cols l)).size ≤
      (encFamily l).size + (extra n + gas n*(2*extra n)) := by
  have t := family_positive l
  unfold solveStep
  cases h : fitsTest l cols with
  | true => simp [content]; omega
  | false =>
    cases eq : tryPairs cols l with
    | none => simp [content]; omega
    | some w => exact trial_bound eq

theorem Poly.solveStep {I : Type} {x : I → Data} {N : I → Nat} {l : ∀ i, Sets (Fin (N i))} {cols : ∀ i, Sets (Fin (N i))} (r : Poly x (fun i => num (N i))) (h : Poly x (fun i => encFamily (l i)))
    (k : Poly x (fun i => encFamily (cols i))) :
    Poly x (fun i => markedState Data.bit encFamily
      (DolloMachine.solveStep (cols i) (l i))) := by
  let E (i : I) := @encFamily (N i)
  let f (i : I) (w : Sets (Fin (N i))) := Data.cell (.bit true) (encFamily w)
  have yes := Poly.const x (.cell (.bit false) (.bit true))
  have no := Poly.const x (.cell (.bit false) (.bit false))
  have next := (Poly.const (extend x E) (.bit true)).pair (Poly.inner x E)
  have choose := Poly.matchOpt (e := E) (f := f) (r.tryPairs k h) no next
  apply ((r.fits h k).ite yes choose).congr
  intro i
  unfold DolloMachine.solveStep
  cases fitsTest (l i) (cols i) <;> cases DolloClosure.tryPairs (cols i) (l i) <;> rfl

theorem Poly.recognize {I : Type} {x : I → Data} {N : I → Nat} {cols : ∀ i, Sets (Fin (N i))} (r : Poly x (fun i => num (N i)))
    (k : Poly x (fun i => encFamily (cols i))) :
    Poly x (fun i => .bit (DolloClosure.recognize (cols i))) := by
  let E (i : I) := @encFamily (N i)
  obtain ⟨b,hb⟩ := r.extra_bound
  obtain ⟨q,hq⟩ := r.gas.num_bound
  have p := Poly.runN (e := E) (d := fun _ => Data.bit)
    (f := fun i => DolloMachine.solveStep (cols i)) (z := fun _ => false)
    r.gas r.start (Poly.const x (.bit false))
    ((r.outer E).solveStep (Poly.inner x E) (k.outer E)) (b + q*(C 2*b))
    (by
      intro i s
      apply (solve_step_bound (cols i) s).trans
      simp only [eval_add,eval_mul,eval_C,E]
      exact Nat.add_le_add_left (Nat.add_le_add (hb i)
        (Nat.mul_le_mul (hq i) (Nat.mul_le_mul_left _ (hb i)))) _)
  exact p.congr (fun i => by rw [solve_eq]; rfl)

end DolloMachine

-- ReadMatrix

namespace DolloMachine
open DolloClosure

def Data.leftD : Data → Data
  | .cell a _ => a
  | .bit _ => .bit false

theorem Poly.tail {I : Type} {x : I → Data} {A : I → Type} {l : ∀ i, List (A i)} {e : ∀ i, A i → Data} (h : Poly x (fun i => pack (e i) (l i))) :
    Poly x (fun i => pack (e i) (l i).tail) := by
  apply h.cellTest.byCases
  · let B := {i // isCell (pack (e i) (l i)) = true}
    have z : Poly (fun i : B => x i.val)
        (fun i => Data.cell ((pack (e i.val) (l i.val)).leftD) (pack (e i.val) (l i.val).tail)) := by
      apply (h.reindex Subtype.val).congr
      intro u
      have p := u.property
      cases ht : l u.val with
      | nil => rw [ht] at p; cases p
      | cons a t => rfl
    exact z.snd
  · apply (Poly.const _ (.bit false)).congr
    intro u
    have p := u.property
    cases ht : l u.val with
    | nil => rfl
    | cons => rw [ht] at p; cases p

theorem Poly.dropN {I : Type} {x : I → Data} {A : I → Type} {l : ∀ i, List (A i)} {e : ∀ i, A i → Data} {n : I → Nat} (h : Poly x (fun i => pack (e i) (l i))) (k : Poly x (fun i => num (n i))) :
    Poly x (fun i => pack (e i) ((l i).drop (n i))) := by
  obtain ⟨b,hb⟩ := h.length_bound
  let acc (i : I) (j : Nat) := pack (e i) ((l i).drop j)
  refine countLoop x n acc k (h.congr (fun i => by simp [acc])) ?_ b
    (fun i j _ => (pack_suffix _ _ _).trans (hb i))
  have z := Poly.id (fun u : Tick n => acc u.1 u.2.val)
  apply (Poly.tail (e := fun u => e u.1) (l := fun u => (l u.1).drop u.2.val) z).congr
  intro u
  simp [acc]

theorem Poly.get {I : Type} {x : I → Data} {A : I → Type} {l : ∀ i, List (A i)} {e : ∀ i, A i → Data} {j : ∀ i, Fin (l i).length} (h : Poly x (fun i => pack (e i) (l i)))
    (k : Poly x (fun i => index (j i))) :
    Poly x (fun i => e i ((l i).get (j i))) := by
  have v : Poly x (fun i => Data.cell (e i ((l i).get (j i)))
      (pack (e i) ((l i).drop ((j i).val+1)))) := by
    apply (h.dropN (n := fun i => (j i).val) k).congr
    intro i
    rw [List.drop_eq_getElem_cons (j i).isLt]
    rfl
  exact v.fst

def rowData (row : List Bool) := pack Data.bit row
def matrixData (rows : List (List Bool)) := pack rowData rows

theorem Poly.firstTrue {I : Type} {x : I → Data} {r : I → List Bool} (h : Poly x (fun i => rowData (r i))) :
    Poly x (fun i => .bit (decide ((r i).head? = some true))) := by
  apply h.cellTest.byCases
  · let B := {i // isCell (rowData (r i)) = true}
    have v : Poly (fun i : B => x i.val)
        (fun i => Data.cell (.bit (decide ((r i.val).head? = some true)))
          (rowData (r i.val).tail)) := by
      apply (h.reindex Subtype.val).congr
      intro u
      have p := u.property
      cases e : r u.val with
      | nil => rw [e] at p; cases p
      | cons a t => cases a <;> rfl
    exact v.fst
  · apply (Poly.const _ (.bit false)).congr
    intro u
    have p := u.property
    cases e : r u.val with
    | nil => rfl
    | cons => rw [e] at p; cases p

theorem Poly.readBit {I : Type} {x : I → Data} {n : I → Nat} {r : I → List Bool} (h : Poly x (fun i => rowData (r i)))
    (k : Poly x (fun i => num (n i))) :
    Poly x (fun i => .bit (decide ((r i)[n i]? = some true))) := by
  have a := Poly.dropN (l := r) (e := fun _ => Data.bit) h k
  exact (Poly.firstTrue (r := fun i => (r i).drop (n i)) a).congr (fun i => by simp)

theorem Poly.rowCount {I : Type} {x : I → Data} {rows : I → List (List Bool)} (h : Poly x (fun i => matrixData (rows i))) :
    Poly x (fun i => num (rows i).length) :=
  Poly.length (l := rows) (e := fun _ => rowData) h

theorem Poly.column {I : Type} {x : I → Data} {n : I → Nat} {rows : I → List (List Bool)} {j : ∀ i, Fin (n i)} (h : Poly x (fun i => matrixData (rows i)))
    (k : Poly x (fun i => index (j i))) :
    Poly x (fun i => encSet (DolloClosure.column (rows i) (j i))) := by
  let L i := List.finRange (rows i).length
  let E (i : I) := @index (rows i).length
  have p := Poly.get (l := fun u : Entry L => rows u.i) (e := fun _ => rowData)
    (j := fun u => u.val) (h.context L E) (Poly.value x L E)
  refine Poly.filter (l := L) (e := E)
    (test := fun i a => decide (a ∈ DolloClosure.column (rows i) (j i))) h.rowCount.finRange ?_
  have v := Poly.readBit (r := fun u : Entry L => (rows u.i).get u.val)
    (n := fun u : Entry L => (j u.i).val) p (k.context L E)
  exact v.congr (fun i => by simp [DolloClosure.column])

theorem Poly.columns {I : Type} {x : I → Data} {n : I → Nat} {rows : I → List (List Bool)} (h : Poly x (fun i => matrixData (rows i)))
    (k : Poly x (fun i => num (n i))) :
    Poly x (fun i => encFamily (DolloClosure.columns (rows i) (n i))) := by
  let L i := List.finRange (n i)
  let E (i : I) := @index (n i)
  have v := Poly.map (l := L) (e := E) (d := fun i j => encSet (DolloClosure.column (rows i) j))
    k.finRange ((h.context L E).column (Poly.value x L E))
  exact v.congr (fun i => by simp only [encFamily,DolloClosure.columns,pack_map,L])

theorem Poly.rect {I : Type} {x : I → Data} {n : I → Nat} {rows : I → List (List Bool)} (h : Poly x (fun i => matrixData (rows i)))
    (k : Poly x (fun i => num (n i))) :
    Poly x (fun i => .bit ((rows i).all (fun r => decide (r.length = n i)))) := by
  let E (_ : I) := rowData
  have a := Poly.length (l := fun u : Entry rows => u.val) (e := fun _ => Data.bit)
    (Poly.value x rows E)
  exact Poly.all (l := rows) (e := E) (test := fun i r => decide (r.length = n i))
    h (a.numEq (k.context rows E))

theorem nonemptyRows :
    Poly (fun u : List Bool × List (List Bool) => matrixData (u.1::u.2))
      (fun u => .bit (decideDollo (u.1::u.2))) := by
  let R (u : List Bool × List (List Bool)) := u.1::u.2
  have h := Poly.id (fun u => matrixData (R u))
  have y := h
  unfold R matrixData at y
  simp only [pack] at y
  have k := Poly.length (l := fun u : List Bool × List (List Bool) => u.1) (e := fun _ => Data.bit) y.fst
  have res := (h.rect k).ite (h.rowCount.recognize (h.columns k)) (Poly.const _ (.bit false))
  apply res.congr
  intro i
  unfold R
  rw [decideDollo]
  split <;> rfl

theorem decidePoly : Poly matrixData (fun rows => .bit (decideDollo rows)) := by
  apply (Poly.id matrixData).cellTest.byCases
  · apply nonemptyRows.cover
    intro u
    have p := u.property
    cases e : u.val with
    | nil => rw [e] at p; cases p
    | cons h t => exact ⟨(h,t),rfl,rfl⟩
  · apply (Poly.const _ (.bit false)).congr
    intro u
    have p := u.property
    cases e : u.val with
    | nil => rfl
    | cons => rw [e] at p; cases p

end DolloMachine

-- Convert

namespace DolloMachine
open Bio.Dollo1 DolloClosure Polynomial

def rowBody (r : List Bool) : Word := r.flatMap fun b => [none,some b]
def rowsBody (rs : List (List Bool)) : Word :=
  rs.flatMap fun r => none :: (rowBody r ++ [some false])

theorem row_word (r : List Bool) : (rowData r).word = rowBody r ++ [some false] := by
  unfold rowData
  induction r <;> simp_all [pack,Data.word,rowBody]

theorem matrix_word (rs : List (List Bool)) :
    (matrixData rs).word = rowsBody rs ++ [some false] := by
  induction rs with
  | nil => rfl
  | cons h t ih =>
    change (Data.cell (rowData h) (matrixData t)).word = _
    rw [Data.word,row_word,ih]
    simp [rowsBody]

theorem row_len (r : List Bool) : (rowBody r).length = 2*r.length := by
  induction r with
  | nil => rfl
  | cons h t ih =>
    change (rowBody t).length+2 = _
    rw [List.length_cons,ih]
    omega

theorem matrix_len (rs : List (List Bool)) :
    (rowsBody rs).length = 2*(encodeRows rs).length := by
  induction rs with
  | nil => rfl
  | cons h t ih =>
    simp only [rowsBody,encodeRows,List.flatMap_cons,List.length_append,
      List.length_cons,List.length_nil,List.length_map,row_len] at ih ⊢
    omega

theorem matrix_size (rs : List (List Bool)) :
    (matrixData rs).size = 2*(encodeRows rs).length+1 := by
  simp [Data.size,matrix_word,matrix_len]

def bitAhead : Test := ⟨0,fun v => v.join.isSome⟩
def readOne := Code.seq (put 1 none) (.seq (move 0 1) (drop 0))
def rowReader := Code.loop bitAhead readOne
def getRow := Code.seq (put 1 none) (.seq rowReader (.seq (put 1 (some false)) (drop 0)))
def readRows := Code.loop (nonempty 0) getRow
def convert := Code.seq readRows (.seq (put 0 (some false)) (back 1))

theorem put1 (x : Token) (w a : Word) :
    Takes (put 1 x) (loads w a [] []) (loads w (x::a) [] []) 1 := by
  apply action
  funext i
  fin_cases i <;> rfl

theorem read_one (b : Bool) (w a : Word) :
    Takes readOne (loads (some b::w) a [] []) (loads w (some b::none::a) [] []) 3 := by
  have copy : Takes (move 0 1) (loads (some b::w) (none::a) [] [])
      (loads (some b::w) (some b::none::a) [] []) 1 := by
    apply action
    funext i
    fin_cases i <;> rfl
  exact (put1 _ _ _).seq (copy.seq (drop0 _ _ _ _ _))

theorem read_row (r : List Bool) (w a : Word) :
    Takes rowReader (loads (r.map some ++ none::w) a [] [])
      (loads (none::w) ((rowBody r).reverse ++ a) [] []) (4*r.length+1) := by
  induction r generalizing a with
  | nil => exact Takes.stop (t := bitAhead) rfl
  | cons b t ih =>
    have v := Takes.more (t := bitAhead) rfl (read_one b (t.map some ++ none::w) a)
      (ih (some b::none::a))
    have e : (rowBody (b::t)).reverse ++ a =
        (rowBody t).reverse ++ some b::none::a := by simp [rowBody]
    rw [e,List.length_cons]
    exact v.mono (by omega)

theorem read_all (rs : List (List Bool)) (a : Word) :
    Takes readRows (loads (encodeRows rs) a [] [])
      (loads [] ((rowsBody rs).reverse ++ a) [] []) (5*(encodeRows rs).length+1) := by
  induction rs generalizing a with
  | nil => exact Takes.stop (t := nonempty 0) rfl
  | cons h t ih =>
    let w := encodeRows t
    let next := some false :: ((rowBody h).reverse ++ none :: a)
    have step : Takes getRow (loads (h.map some ++ none::w) a [] [])
        (loads w next [] []) (1+(4*h.length+1+(1+1))) :=
      (put1 _ _ _).seq ((read_row h w (none::a)).seq
        ((put1 _ _ _).seq (drop0 _ _ _ _ _)))
    have alive : (nonempty 0).run (loads (h.map some ++ none::w) a [] []) = true := by
      cases h <;> rfl
    have v := Takes.more alive step (ih next)
    have e : (rowsBody (h::t)).reverse ++ a = (rowsBody t).reverse ++ next := by
      simp [rowsBody,next]
    have u : encodeRows (h::t) = h.map some ++ none::w := by simp [encodeRows,w]
    rw [u,e,List.length_append,List.length_cons,List.length_map]
    exact v.mono (by unfold w; omega)

theorem convert_ok (rs : List (List Bool)) :
    Takes convert (ready (encodeRows rs)) (ready (matrixData rs).word)
      (11*(encodeRows rs).length+3) := by
  have step := read_all rs []
  rw [List.append_nil] at step
  have r := back1 [some false] (rowsBody rs).reverse []
  rw [List.reverse_reverse,List.length_reverse,matrix_len] at r
  rw [ready_loads,ready_loads,matrix_word]
  exact (step.seq ((put0 _ _ _ _ _).seq r)).mono (by omega)

/-- A polynomial bound for the exact row-delimited input of the proposed specification. -/
theorem decision_tm :
    Nonempty (Turing.TM2ComputableInPolyTime matrixEncoding.encode
      Computability.encodeBool decideDollo) := by
  obtain ⟨p,b,hp⟩ := decidePoly
  let bound : Bound := C 11*X+C 4+b.comp (C 2*X+C 1)
  refine ⟨certified (.seq convert p) bound ?_⟩
  intro rs
  have exec := (hp rs).2 []
  rw [List.append_nil,List.append_nil] at exec
  obtain ⟨k,hk,le⟩ := (convert_ok rs).seq exec
  refine ⟨k,hk,?_⟩
  change k + 1 ≤ bound.eval (encodeRows rs).length
  rw [matrix_size] at le
  simp only [bound,eval_add,eval_C,eval_mul,eval_X,eval_comp]
  omega

theorem inP : InP matrixEncoding OneDollo :=
  ⟨decideDollo,decision_tm,decideDollo_correct⟩
end DolloMachine

theorem Bio.persistent_phylogeny_1_dollo_complexity.proof :
    Bio.Dollo1.InP Bio.Dollo1.matrixEncoding Bio.Dollo1.OneDollo ∨
      Bio.Dollo1.NPComplete Bio.Dollo1.matrixEncoding Bio.Dollo1.OneDollo :=
  Or.inl DolloMachine.inP
