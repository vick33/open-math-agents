import OptimistMaximal
namespace OptimistAbundance
open OptimistWitness OptimistExtremal
open Finset

def bornOffsets : Finset ℤ := {-3,-4,-5,1,-1,-2,3,4}
def seedOffsets (m : ℤ) : Finset ℤ :=
  (univ : Finset (Fin 10)).image fun p =>
    I 10 p.val ((m-10)/4) - V 10 (ten p).val ((m-10)/4)
def centers (m : ℤ) := seedOffsets m ∪ bornOffsets

theorem centers_card (m : ℤ) : (centers m).card ≤ 18 := by
  have b : bornOffsets.card=8 := by decide
  have s : (seedOffsets m).card ≤ 10 := (Finset.card_image_le).trans (by simp)
  have both := Finset.card_union_le (seedOffsets m) bornOffsets
  unfold centers; omega

theorem seed_graph {i v : ℤ} (h : Seed i v) :
    ∃ p : Fin 10, i=p.val ∧ v=(ten p).val := by
  unfold Seed at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0,rfl,rfl⟩
  · exact ⟨1,rfl,rfl⟩
  · exact ⟨2,rfl,rfl⟩
  · exact ⟨3,rfl,rfl⟩
  · exact ⟨4,rfl,rfl⟩
  · exact ⟨5,rfl,rfl⟩
  · exact ⟨6,rfl,rfl⟩
  · exact ⟨7,rfl,rfl⟩
  · exact ⟨8,rfl,rfl⟩
  · exact ⟨9,rfl,rfl⟩

theorem only_centers {m i v : ℤ} (h : Tracked m i v) : i-v ∈ centers m := by
  obtain ⟨u,a,b,t,hu,ht,ha0,ha,hb0,hb,rfl,rfl,rfl,h | h⟩ := h
  · obtain ⟨rfl,hs⟩ := h
    obtain ⟨p,rfl,rfl⟩ := seed_graph hs
    apply Finset.mem_union.mpr (Or.inl _)
    apply Finset.mem_image.mpr
    exact ⟨p,mem_univ _,by rw [show (10+4*t-10)/4=t by omega]⟩
  · apply Finset.mem_union.mpr (Or.inr _)
    obtain ⟨hu',h⟩ := h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals simp only [bornOffsets,Finset.mem_insert,Finset.mem_singleton,I,V]
    all_goals split_ifs <;> omega

/-- Clockwise distance between two indices on the circle of size n. -/
def clockwise (n b j : ℤ) := if b ≤ j then j-b else j+n-b

theorem distance_at_insertion (n a b j : ℤ) (hn : 0 < n) (ha : 1 ≤ a ∧ a ≤ n)
    (hb : 0 ≤ b ∧ b < n) (hj : 0 ≤ j ∧ j < n) :
    let d := clockwise n b j
    let d' := clockwise (n+1) (position n a b) (position n a j)
    d ≤ d' ∧ d' ≤ d+1 := by
  simp only [clockwise,position]
  split_ifs <;> omega

theorem value_at_insertion (a v : ℤ) : v ≤ letter a v ∧ letter a v ≤ v+1 := by
  unfold letter; split_ifs <;> omega

def normalize (n d : ℤ) := if d<0 then d+n+1 else d

theorem forbidden_from_old (n a i v : ℤ) (ha : 1 ≤ a ∧ a ≤ n)
    (bad : position n a i=letter a v) :
    ∃ δ ∈ ({-1,0,1} : Finset ℤ), a=normalize n (i-v+δ) := by
  by_cases hi : i < a <;> by_cases hv : v < a
  · refine ⟨0,by decide,?_⟩
    simp [position,letter,hi,hv] at bad
    unfold normalize; split_ifs <;> omega
  · refine ⟨-1,by decide,?_⟩
    simp [position,letter,hi,hv] at bad
    unfold normalize; split_ifs <;> omega
  · refine ⟨1,by decide,?_⟩
    simp [position,letter,hi,hv] at bad
    unfold normalize; split_ifs <;> omega
  · refine ⟨0,by decide,?_⟩
    simp [position,letter,hi,hv] at bad
    unfold normalize; split_ifs <;> omega

end OptimistAbundance

namespace OptimistAbundance
open OptimistWitness OptimistExtremal OptimistBack OptimistLift
open Finset

/-- Embeddings of the original positions and values after r insertions. -/
structure Lineage {m : ℕ} (f : Fin m → Fin m) (r : ℕ) (g : Fin (m+r) → Fin (m+r)) where
  idx : Fin m → Fin (m+r)
  value : Fin m → Fin (m+r)
  origin : Fin (m+r)
  unique : Function.Injective idx
  agrees : ∀ i, g (idx i)=value (f i)
  index_bounds : ∀ i, (i.val:ℤ) ≤ clockwise (m+r : ℕ) origin.val (idx i).val ∧
    clockwise (m+r : ℕ) origin.val (idx i).val ≤ (i.val:ℤ)+r
  value_bounds : ∀ v, (v.val:ℤ) ≤ (value v).val ∧ ((value v).val:ℤ) ≤ (v.val:ℤ)+r

def initial {m : ℕ} (hm : 0 < m) (f : Fin m → Fin m) : Lineage f 0 f where
  idx := id
  value := id
  origin := ⟨0,hm⟩
  unique := Function.injective_id
  agrees := fun _ => rfl
  index_bounds := by intro i; simp [clockwise]
  value_bounds := by intro v; simp

def grow {m r : ℕ} {f : Fin m → Fin m} {g : Fin (m+r) → Fin (m+r)}
    (L : Lineage f r g) (a : Fin ((m+r)+1)) (ha : 1 ≤ a.val) : Lineage f (r+1) (back a g) where
  idx := fun i => a.succAbove (L.idx i)-a
  value := fun v => a.succAbove (L.value v)
  origin := a.succAbove L.origin-a
  unique := by
    intro x y he
    apply L.unique
    apply (Fin.strictMono_succAbove a).injective
    simpa using congrArg (fun z => z+a) he
  agrees := by intro i; simp [back,L.agrees]
  index_bounds := by
    intro i
    rw [old_index,old_index,show ((m+(r+1) : ℕ):ℤ)=((m+r:ℕ):ℤ)+1 by omega]
    have hb := L.index_bounds i
    have d := distance_at_insertion (m+r : ℕ) a.val L.origin.val (L.idx i).val
      (by have := L.origin.isLt; omega) (by have := a.isLt; omega)
      (by have := L.origin.isLt; omega) (by have := (L.idx i).isLt; omega)
    omega
  value_bounds := by
    intro v
    rw [old_value]
    have h := L.value_bounds v
    have t := value_at_insertion a.val (L.value v).val
    omega

def signedOffsets {N : ℕ} (g : Fin N → Fin N) : Finset ℤ :=
  (univ : Finset (Fin N)).image fun j => (j.val:ℤ)-(g j).val

theorem signed_size_with (D : Finset ℤ) (small : D.card ≤ 18) {m r : ℕ} {f : Fin m → Fin m} {g : Fin (m+r) → Fin (m+r)}
    (L : Lineage f r g) (tracked : ∀ i, (i.val:ℤ)-(f i).val ∈ D) :
    (signedOffsets g).card ≤ 36*(2*r+1)+r := by
  classical
  let N := m+r
  let e : Finset ℤ := Icc (-(r:ℤ)) r
  let band : Finset ℤ := (D ×ˢ e).image fun p => p.1 + L.origin.val + p.2
  let holes := ((univ : Finset (Fin m)).image L.idx)ᶜ
  let extra := holes.image fun j => (j.val:ℤ)-(g j).val
  have nh : holes.card=r := by
    dsimp only [holes]
    rw [Finset.card_compl,Finset.card_image_of_injective _ L.unique]
    simp
  have ne : e.card=2*r+1 := by simp [e,Int.card_Icc]; omega
  have nb : band.card ≤ 18*(2*r+1) := by
    exact (Finset.card_image_le).trans (by rw [Finset.card_product,ne]; exact Nat.mul_le_mul_right _ small)
  have nx : extra.card ≤ r := Finset.card_image_le.trans nh.le
  let shifted := band.image fun d => d-(N:ℤ)
  have combined : signedOffsets g ⊆ (band ∪ shifted) ∪ extra := by
    unfold signedOffsets
    apply (Finset.image_subset_iff (s := (univ : Finset (Fin (m+r)))) (f := fun j => (j.val:ℤ)-(g j).val) (t := (band ∪ shifted) ∪ extra)).mpr
    intro j _
    by_cases hj : j ∈ (univ : Finset (Fin m)).image L.idx
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hj
      rw [←hi,L.agrees]
      let d := clockwise (N:ℤ) L.origin.val (L.idx i).val
      let err := (d - i.val) - ((L.value (f i)).val - ((f i).val:ℤ))
      have hx := L.index_bounds i
      change (i.val:ℤ) ≤ d ∧ d ≤ (i.val:ℤ)+r at hx
      have hy := L.value_bounds (f i)
      have ee : err ∈ e := by
        apply Finset.mem_Icc.mpr
        dsimp only [err]; omega
      let h := (i.val:ℤ)-(f i).val+L.origin.val+err
      have hit : h ∈ band := Finset.mem_image.mpr
        ⟨((i.val:ℤ)-(f i).val, err),Finset.mem_product.mpr ⟨tracked i,ee⟩,rfl⟩
      apply Finset.mem_union_left
      by_cases ord : L.origin.val ≤ (L.idx i).val
      · apply Finset.mem_union_left
        convert hit using 1
        dsimp [h,err,d,clockwise]
        simp only [show ((L.origin.val:ℤ) ≤ (L.idx i).val) by exact_mod_cast ord,if_true]
        ring
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨h,hit,by
          dsimp [h,err,d,clockwise]
          simp only [show ¬((L.origin.val:ℤ) ≤ (L.idx i).val) by exact_mod_cast ord,if_false]
          ring⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨j,Finset.mem_compl.mpr hj,rfl⟩
  have h1 := Finset.card_le_card combined
  have h2 := Finset.card_union_le (band ∪ shifted) extra
  have h3 := Finset.card_union_le band shifted
  have h4 : shifted.card ≤ band.card := Finset.card_image_le
  omega

theorem signed_size {m r : ℕ} {f : Fin m → Fin m} {g : Fin (m+r) → Fin (m+r)}
    (L : Lineage f r g) (tracked : ∀ i, Tracked m i.val (f i).val) :
    (signedOffsets g).card ≤ 36*(2*r+1)+r :=
  signed_size_with _ (centers_card m) L (fun i => only_centers (tracked i))

end OptimistAbundance

namespace OptimistAbundance
open OptimistWitness OptimistExtremal OptimistBack OptimistLift
open Finset
def allowed {N : ℕ} (g : Fin N → Fin N) : Finset (Fin (N+1)) :=
  (univ.erase 0).filter fun a => ∀ i, back a g i ≠ i

theorem bad_pivot {N : ℕ} (g : Fin N → Fin N) (a : Fin (N+1)) (ha : a ≠ 0)
    (bad : ¬∀ i, back a g i ≠ i) :
    ∃ d ∈ signedOffsets g, ∃ t ∈ ({-1,0,1} : Finset ℤ), (a.val:ℤ)=normalize N (d+t) := by
  obtain ⟨i,hi⟩ := Classical.not_forall.mp bad
  have he : back a g i=i := Classical.not_not.mp hi
  have neq : i+a ≠ a := by
    intro h
    have iz : i=0 := by simpa using congrArg (fun z => z-a) h
    subst i
    exact ha ((back_zero a g).symm.trans he)
  have old (z : Fin (N+1)) : z ≠ a → ∃ j, a.succAbove j=z :=
    Fin.succAboveCases a (fun h => (h rfl).elim) (fun u _ => ⟨u,rfl⟩) z
  obtain ⟨j,hj⟩ := old (i+a) neq
  have ind : a.succAbove j-a=i := by rw [hj,add_sub_cancel_right]
  have ix : position N a.val j.val=(i.val:ℤ) := (old_index a j).symm.trans (congrArg (fun z : Fin (N+1) => (z.val:ℤ)) ind)
  have vx : letter a.val (g j).val=((back a g i).val:ℤ) := by
    rw [←old_value]; change _ = ((lift a g (i+a)).val : ℤ)
    rw [←hj,lift_old]
  have valpos : 1 ≤ a.val := by by_contra neg; exact ha (Fin.ext (by change a.val=0; omega))
  obtain ⟨t,tm,h⟩ := forbidden_from_old (N:ℤ) a.val j.val (g j).val (by have := a.isLt; omega) (by rw [ix,vx,he])
  exact ⟨(j.val:ℤ)-(g j).val,Finset.mem_image.mpr ⟨j,mem_univ _,rfl⟩,t,tm,h⟩

theorem allowed_lower {N : ℕ} (g : Fin N → Fin N) : N ≤ (allowed g).card+3*(signedOffsets g).card := by
  classical
  let pos : Finset (Fin (N+1)) := univ.erase 0
  let bad := pos \ allowed g
  let S := signedOffsets g
  let off : Finset ℤ := {-1,0,1}
  let cover := (S ×ˢ off).image fun t => normalize N (t.1+t.2)
  have small : cover.card ≤ 3*S.card := Finset.card_image_le.trans (by rw [Finset.card_product,show off.card=3 by decide]; omega)
  have hbad : bad.card ≤ cover.card := by
    apply Finset.card_le_card_of_injOn (fun a : Fin (N+1) => (a.val:ℤ))
    · intro a ha
      have hh := Finset.mem_sdiff.mp ha
      have hp := (Finset.mem_erase.mp hh.1).1
      have miss : ¬∀ i, back a g i≠i := fun hok => hh.2 (Finset.mem_filter.mpr ⟨hh.1,hok⟩)
      obtain ⟨d,hd,t,ht,eq⟩ := bad_pivot g a hp miss
      exact Finset.mem_image.mpr ⟨(d,t),Finset.mem_product.mpr ⟨hd,ht⟩,eq.symm⟩
    · intro x _ y _ eq; change (x.val:ℤ)=(y.val:ℤ) at eq
      exact Fin.ext (by exact_mod_cast eq)
  have total : bad.card+(allowed g).card=pos.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have npos : pos.card=N := by simp [pos]
  dsimp only [S] at small
  omega

theorem linear_branching {m r : ℕ} {f : Fin m → Fin m} {g : Fin (m+r) → Fin (m+r)}
    (L : Lineage f r g) (tracked : ∀ i, Tracked m i.val (f i).val) :
    m+r ≤ (allowed g).card + 219*r+108 := by
  have d := signed_size L tracked
  have a := allowed_lower g
  omega

end OptimistAbundance

namespace OptimistAbundance
open OptimistWitness OptimistSharp OptimistExtremal OptimistBack OptimistLift OptimistEndpoint OMA.S_oeis_a345453
open Finset

theorem back_unique {n : ℕ} {a b : Fin (n+1)} {f g : Fin n → Fin n} (he : back a f = back b g) :
    a=b ∧ f=g := by
  have ab : a=b := by simpa using congrFun he 0
  subst b
  refine ⟨rfl,?_⟩
  funext u
  apply (Fin.strictMono_succAbove a).injective
  simpa [back] using congrFun he (a.succAbove u-a)

structure Family {m : ℕ} (f : Fin m → Fin m) (k A r : ℕ) where
  get : Fin (A^r) → Fin (m+r) → Fin (m+r)
  separate : Function.Injective get
  bij : ∀ i, Function.Bijective (get i)
  first : ∀ i, First (get i) (k+r)
  lineage : ∀ i, Lineage f r (get i)

noncomputable def choosePivot {n A : ℕ} (g : Fin n → Fin n) (h : A ≤ (allowed g).card) :
    Fin A ↪ {a // a ∈ allowed g} :=
  (Fin.castLEEmb (show A ≤ Fintype.card {a // a ∈ allowed g} by simpa using h)).trans
    (Fintype.equivFin {a // a ∈ allowed g}).symm.toEmbedding

noncomputable def grow_family {m k A r : ℕ} {f : Fin m → Fin m} (F : Family f k A r)
    (tracked : ∀ i, Tracked m i.val (f i).val) (room : A+219*r+108 ≤ m+r) :
    Family f k A (r+1) := by
  classical
  have cap (u : Fin (A^r)) : A ≤ (allowed (F.get u)).card := by
    have := linear_branching (F.lineage u) tracked
    omega
  let split : Fin (A^(r+1)) ≃ Fin (A^r) × Fin A := (finCongr (pow_succ A r)).trans finProdFinEquiv.symm
  let sel (u : Fin (A^r)) := choosePivot (F.get u) (cap u)
  let pair (v : Fin (A^r) × Fin A) := back (sel v.1 v.2).val (F.get v.1)
  have d (v : Fin (A^r) × Fin A) : ∀ j, pair v j ≠ j := (Finset.mem_filter.mp (sel v.1 v.2).property).2
  have nonzero (v : Fin (A^r) × Fin A) : 1 ≤ (sel v.1 v.2).val.val := by
    have nn := (Finset.mem_erase.mp (Finset.mem_filter.mp (sel v.1 v.2).property).1).1
    by_contra neg
    exact nn (Fin.ext (by change (sel v.1 v.2).val.val=0; omega))
  have pinj : Function.Injective pair := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    have both := back_unique he
    have xy : x=y := F.separate both.2
    subst y
    have ij : i=j := (sel x).injective (Subtype.ext both.1)
    subst j; rfl
  exact {
    get := fun x => pair (split x)
    separate := pinj.comp split.injective
    bij := fun x => back_bij _ (F.bij _)
    first := fun x => first_back _ (F.first _) (d (split x))
    lineage := fun x => grow (F.lineage _) _ (nonzero (split x)) }

theorem make_family {m k : ℕ} (hm : 0 < m) (f : Fin m → Fin m) (hf : Function.Bijective f)
    (hit : First f k) (tracked : ∀ i, Tracked m i.val (f i).val)
    (A r : ℕ) (room : ∀ j < r, A+219*j+108 ≤ m+j) : Nonempty (Family f k A r) := by
  induction r with
  | zero =>
    have sep : Function.Injective (fun (_ : Fin (A^0)) => f) := by
      intro x y _
      apply Fin.ext
      have hx := x.isLt
      have hy := y.isLt
      simp only [pow_zero] at hx hy; omega
    exact ⟨⟨fun _ => f,sep,fun _ => hf,fun _ => hit,fun _ => initial hm f⟩⟩
  | succ r ih =>
    obtain ⟨F⟩ := ih (fun j hj => room j (by omega))
    exact ⟨grow_family F tracked (room r (by omega))⟩

theorem family_count {m k A r : ℕ} {f : Fin m → Fin m} (F : Family f k A r) :
    A^r ≤ count (m+r) (k+r) := by
  classical
  let encode (i : Fin (A^r)) : OptimistTail.Level (m+r) (k+r) :=
    ⟨Equiv.ofBijective (F.get i) (F.bij i),F.first i⟩
  have inj : Function.Injective encode := by
    intro i j h
    exact F.separate (congrArg (fun (v : OptimistTail.Level (m+r) (k+r)) => (v.val : Fin (m+r) → Fin (m+r))) h)
  have bound := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_fin,Fintype.card_subtype] at bound
  exact bound

/-- At least (n/2)^(n/1000) distinct maximal-duration permutations, with
natural quotients. The logarithm of their count has order n log n. -/
theorem abundant_extrema (n : ℕ) (hn : 10000 ≤ n) : (n/2)^(n/1000) ≤ count n (n-2) := by
  let t := (n-n/1000-10)/4
  let m := 10+4*t
  let r := n-m
  have mpos : 10 ≤ m := by dsimp [m]; omega
  have sm : m ≤ n-n/1000 := by dsimp [m,t]; omega
  have near : n-n/1000 ≤ m+3 := by dsimp [m,t]; omega
  have tot : m+r=n := by dsimp [r]; omega
  have rt : n/1000 ≤ r := by dsimp [r]; omega
  have room (j : ℕ) (hj : j < r) : n/2+219*j+108 ≤ m+j := by dsimp [r] at hj; omega
  have run : Run m (8+4*t) (Tracked m) := by exact_mod_cast block_runs t
  obtain ⟨f,hf,hit,tr⟩ := run
  obtain ⟨F⟩ := make_family (by omega) f hf hit tr (n/2) r room
  have many := (Nat.pow_le_pow_right (show 0 < n/2 by omega) rt).trans (family_count F)
  have duration : (8+4*t)+r=n-2 := by dsimp [m] at tot; omega
  rwa [tot,duration] at many

end OptimistAbundance

