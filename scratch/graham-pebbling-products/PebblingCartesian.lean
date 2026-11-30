import OMAStatements.S_opg_pebbling_a_cartesian_product

/-! # Integer pebbling bounds for Cartesian products
This file uses the move relation and the natural-valued pebbling number in the
Left to Solve formalization of Graham's conjecture. The finite distribution
method and slice arguments are described in the accompanying README.
-/
namespace PebblingProgress
open OMA.S_opg_pebbling_a_cartesian_product
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Reach (G : SimpleGraph V) (D E : V→ℕ) := Relation.ReflTransGen (PebbleStep G) D E
abbrev Covers (G : SimpleGraph V) (D T : V→ℕ) := ∃ E, Reach G D E ∧ T≤E
def outCount (M : Multiset (V×V)) (v : V) := (M.map Prod.fst).count v
def inCount (M : Multiset (V×V)) (v : V) := (M.map Prod.snd).count v
def Balance (D T : V→ℕ) (M : Multiset (V×V)) : Prop :=
  ∀v, T v+2*outCount M v ≤ D v+inCount M v
def Supports (G : SimpleGraph V) (M : Multiset (V×V)) : Prop := ∀e∈M,G.Adj e.1 e.2

private theorem enabled {D T : V→ℕ} {M : Multiset (V×V)} (bal : Balance D T M) (need : ¬T≤D) :
    ∃ e∈M,2≤D e.1 := by
  by_contra! h
  have cmp (v : V) : outCount M v ≤ inCount M v := by
    rcases Nat.eq_zero_or_pos (outCount M v) with z|p
    · simp [z]
    · obtain ⟨e,he,rfl⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp p)
      have := h e he
      have := bal e.1
      omega
  have need' : ∃v,D v<T v := by simpa only [Pi.le_def,not_forall,not_le] using need
  obtain ⟨v,hv⟩ := need'
  have strict : outCount M v < inCount M v := by have := bal v; omega
  have sums := Finset.sum_lt_sum (s:=Finset.univ) (fun u _ => cmp u) ⟨v,Finset.mem_univ _,strict⟩
  have degrees (f : V×V→V) : ∑u, (M.map f).count u=M.card := by
    rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a),Multiset.card_map]
  exact (not_lt_of_ge ((degrees Prod.fst).trans (degrees Prod.snd).symm).ge) sums

private theorem realize {G : SimpleGraph V} (D T : V→ℕ) (M : Multiset (V×V))
    (sup : Supports G M) (bal : Balance D T M) : Covers G D T := by
  by_cases done : T≤D
  · exact ⟨D,.refl,done⟩
  obtain ⟨⟨u,v⟩,mem,hu⟩ := enabled bal done
  obtain ⟨N,rfl⟩ := Multiset.exists_cons_of_mem mem
  have adj := sup (u,v) (by simp)
  have ne : u≠v := adj.ne
  let E := Function.update (Function.update D u (D u-2)) v (D v+1)
  have step : PebbleStep G D E := ⟨u,v,adj,hu,rfl⟩
  have next : Balance E T N := by
    intro w
    have bw := bal w
    by_cases wv : w=v
    · subst w
      simp [outCount,inCount,ne,Ne.symm ne] at bw
      simp [E,outCount,inCount]
      omega
    by_cases wu : w=u
    · subst w
      simp [outCount,inCount,ne,Ne.symm ne] at bw
      simp [E,outCount,inCount,ne]
      change 2≤D u at hu
      omega
    · simpa [E,outCount,inCount,wv,wu] using bw
  obtain ⟨F,ef,fin⟩ := realize E T N (fun e he => sup e (Multiset.mem_cons_of_mem he)) next
  exact ⟨F,(Relation.ReflTransGen.single step).trans ef,fin⟩
termination_by M.card
decreasing_by
  simp_all [Multiset.card_cons]

private theorem step_balance {G : SimpleGraph V} {D E : V→ℕ} (st : PebbleStep G D E) :
    ∃ e : V×V, G.Adj e.1 e.2 ∧ Balance D E {e} := by
  obtain ⟨u,v,adj,hu,rfl⟩ := st
  refine ⟨(u,v),adj,?_⟩
  intro w
  have ne := adj.ne
  by_cases wv : w=v
  · subst w; simp [outCount,inCount,ne,Ne.symm ne]
  by_cases wu : w=u
  · subst w; simp [outCount,inCount,ne]; omega
  · simp [outCount,inCount,wu,wv]

theorem balance_add {D E T : V→ℕ} {M N : Multiset (V×V)} (b : Balance D E M) (c : Balance E T N) :
    Balance D T (M+N) := by
  intro v
  have h := b v
  have h' := c v
  simp only [outCount,inCount,Multiset.map_add,Multiset.count_add] at *
  omega

/-- A nonnegative integer multiset of directed moves with vertex balance is
both necessary and sufficient, for an arbitrary target distribution. -/
theorem covers_iff_flow {G : SimpleGraph V} {D T : V→ℕ} :
    Covers G D T ↔ ∃M : Multiset (V×V), Supports G M ∧ Balance D T M := by
  refine ⟨?_,fun ⟨M,hs,hb⟩ => realize D T M hs hb⟩
  rintro ⟨E,tr,le⟩
  suffices ex : ∃M, Supports G M ∧ Balance D E M by
    obtain ⟨M,h,b⟩ := ex
    exact ⟨M,h,fun v => (Nat.add_le_add_right (le v) _).trans (b v)⟩
  clear le
  induction tr with
  | refl => exact ⟨0,by simp [Supports],by simp [Balance,outCount,inCount]⟩
  | tail _ st ih =>
    obtain ⟨M,s,b⟩ := ih
    obtain ⟨e,he,hb⟩ := step_balance st
    refine ⟨M+{e},?_,balance_add b hb⟩
    intro a ha
    rcases Multiset.mem_add.mp ha with h|h
    · exact s a h
    · simpa only [Multiset.mem_singleton.mp h] using he

end PebblingProgress

namespace PebblingProgress
open OMA.S_opg_pebbling_a_cartesian_product
variable {V : Type} [Fintype V] [DecidableEq V]

def pile (r : V) (n : ℕ) (u : V) := if u=r then n else 0

@[simp] theorem pile_sum (r : V) (n : ℕ) : ∑u, pile r n u=n := by classical simp [pile]
theorem pile_le {r : V} {n : ℕ} {D : V→ℕ} : pile r n ≤ D ↔ n≤D r := by
  constructor
  · intro l; simpa [pile] using l r
  · intro l u; by_cases eq : u=r <;> simp [pile,eq,l]
theorem pile_add (r : V) (n m : ℕ) : pile r (n+m)=pile r n+pile r m := by
  funext u; by_cases eq : u=r <;> simp [pile,eq]

theorem covers_of_le {G : SimpleGraph V} {D T : V→ℕ} (h : T≤D) : Covers G D T := ⟨D,.refl,h⟩
theorem covers_mono {G : SimpleGraph V} {D E T U : V→ℕ} (h : Covers G D T) (de : D≤E) (ut : U≤T) :
    Covers G E U := by
  obtain ⟨M,hs,hb⟩ := covers_iff_flow.mp h
  exact covers_iff_flow.mpr ⟨M,hs,fun v => (Nat.add_le_add_right (ut v) _).trans ((hb v).trans (Nat.add_le_add_right (de v) _))⟩

theorem covers_trans {G : SimpleGraph V} {D E T : V→ℕ} (h : Covers G D E) (g : Covers G E T) :
    Covers G D T := by
  obtain ⟨M,s,b⟩ := covers_iff_flow.mp h
  obtain ⟨N,t,c⟩ := covers_iff_flow.mp g
  exact covers_iff_flow.mpr ⟨M+N,(fun e he => (Multiset.mem_add.mp he).elim (s e) (t e)),balance_add b c⟩

theorem covers_add {G : SimpleGraph V} {D E T U : V→ℕ} (h : Covers G D T) (g : Covers G E U) :
    Covers G (D+E) (T+U) := by
  obtain ⟨M,s,b⟩ := covers_iff_flow.mp h
  obtain ⟨N,t,c⟩ := covers_iff_flow.mp g
  apply covers_iff_flow.mpr
  refine ⟨M+N,(fun e he => (Multiset.mem_add.mp he).elim (s e) (t e)),?_⟩
  intro v
  have x := b v
  have y := c v
  simp only [Pi.add_apply,outCount,inCount,Multiset.map_add,Multiset.count_add] at *
  omega

theorem take_subdist (D : V→ℕ) (k : ℕ) (hk : k≤∑v,D v) : ∃A : V→ℕ,A≤D ∧ ∑v,A v=k := by
  induction k with
  | zero => exact ⟨0,fun _ => Nat.zero_le _,by simp⟩
  | succ k ih =>
    obtain ⟨A,le,tot⟩ := ih (by omega)
    have more : ∃v,A v<D v := by
      by_contra! h
      have all := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => h u)
      omega
    obtain ⟨v,hv⟩ := more
    refine ⟨A+pile v 1,?_,?_⟩
    · intro u; by_cases e : u=v
      · subst u; simpa [pile] using hv
      · simpa [pile,e] using le u
    · simp [Finset.sum_add_distrib,tot]

theorem cover_at_least {G : SimpleGraph V} {k : ℕ} (sol : Solvable G k) {D : V→ℕ}
    (hk : k≤∑v,D v) (r : V) : Covers G D (pile r 1) := by
  obtain ⟨A,le,tot⟩ := take_subdist D k hk
  obtain ⟨E,tr,er⟩ := sol A tot r
  exact covers_mono (show Covers G A (pile r 1) from ⟨E,tr,pile_le.mpr er⟩) le le_rfl

theorem lift_packets {G : SimpleGraph V} {q : ℕ} (sol : Solvable G q) (r : V) (n : ℕ) (D : V→ℕ)
    (many : q*n≤∑v,D v) : Covers G D (pile r n) := by
  induction n generalizing D with
  | zero => exact covers_of_le (pile_le.mpr (Nat.zero_le _))
  | succ n ih =>
    rw [Nat.mul_succ] at many
    obtain ⟨A,ad,atot⟩ := take_subdist D q (by omega)
    have recov : (D-A)+A=D := by funext u; exact Nat.sub_add_cancel (ad u)
    have rest : q*n≤∑v,(D-A) v := by 
      have e := congrArg (fun X : V→ℕ => ∑v,X v) recov
      simp only [Pi.add_apply,Finset.sum_add_distrib,atot] at e
      omega
    have h := covers_add (ih _ rest) (cover_at_least sol atot.ge r)
    rw [←pile_add] at h
    rwa [recov] at h

theorem move_pile {G : SimpleGraph V} {u v : V} (adj : G.Adj u v) (n : ℕ) :
    Covers G (pile u (2*n)) (pile v n) := by
  apply covers_iff_flow.mpr
  refine ⟨Multiset.replicate n (u,v),?_,?_⟩
  · intro e he
    have eq := Multiset.eq_of_mem_replicate he
    simpa [eq] using adj
  · intro x
    have ne := adj.ne
    by_cases h : x=u
    · subst x; simp [pile,outCount,inCount,ne]
    by_cases g : x=v
    · subst x; simp [pile,outCount,inCount,Multiset.count_replicate,Ne.symm ne,ne]
    · simp [pile,outCount,inCount,Multiset.count_replicate,h,g,Ne.symm h,Ne.symm g]

private theorem walk_pile {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    Covers G (pile u (2^p.length)) (pile v 1) := by
  induction p with
  | nil => exact covers_of_le (by simp)
  | cons adj p ih =>
    simpa [pow_succ,Nat.mul_comm] using covers_trans (move_pile adj (2^p.length)) ih

theorem number_solvable {G : SimpleGraph V} (con : G.Connected) : Solvable G (pebblingNumber G) := by
  classical
  change sInf {k | Solvable G k} ∈ {k | Solvable G k}
  apply Nat.sInf_mem
  let walk (u v : V) : G.Walk u v := (con u v).some
  let cost := fun u v => 2^(walk u v).length
  let big := ∑u,∑v,cost u v
  refine ⟨Fintype.card V*big+1,?_⟩
  intro D total r
  have heavy : ∃u,big≤D u := by
    by_contra! none
    have ub := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => (none u).le)
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at ub
    omega
  obtain ⟨u,hu⟩ := heavy
  have cap : cost u r ≤ big := (Finset.single_le_sum (f:=cost u) (fun v _ => Nat.zero_le _) (Finset.mem_univ r)).trans
    (Finset.single_le_sum (f:=fun a => ∑v,cost a v) (fun a _ => Nat.zero_le _) (Finset.mem_univ u))
  obtain ⟨E,tr,er⟩ := covers_mono (walk_pile (walk u r)) (pile_le.mpr (cap.trans hu)) le_rfl
  exact ⟨E,tr,pile_le.mp er⟩

end PebblingProgress

namespace PebblingProgress
open OMA.S_opg_pebbling_a_cartesian_product
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private theorem counts_embed (j : V ↪ W) (M : Multiset (V×V)) (v : V) :
    let N := M.map fun e => (j e.1,j e.2)
    outCount N (j v)=outCount M v ∧ inCount N (j v)=inCount M v := by
  induction M using Multiset.induction_on with
  | empty => simp [outCount,inCount]
  | cons e M ih =>
    obtain ⟨a,b⟩ := ih
    simp only [outCount,inCount,Multiset.map_cons,Multiset.count_cons,EmbeddingLike.apply_eq_iff_eq] at *
    exact ⟨by rw [a],by rw [b]⟩

private theorem out_of_range (j : V ↪ W) (M : Multiset (V×V)) {x : W} (hx : x∉Set.range j) :
    outCount (M.map fun e => (j e.1,j e.2)) x=0 := by
  apply Multiset.count_eq_zero.mpr
  intro mem
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp mem
  obtain ⟨e,_,rfl⟩ := Multiset.mem_map.mp hy
  exact hx ⟨e.1,rfl⟩

/-- Move a distribution supported on an embedded copy of a graph, allowing extra
pebbles anywhere in the ambient graph. -/
theorem covers_embed {G : SimpleGraph V} {H : SimpleGraph W} (j : V ↪ W)
    (edges : ∀u v,G.Adj u v → H.Adj (j u) (j v)) {D T : V→ℕ} {A B : W→ℕ}
    (h : Covers G D T) (src : ∀v,D v≤A (j v)) (tgt : ∀v,B (j v)≤T v)
    (outside : ∀x∉Set.range j,B x=0) : Covers H A B := by
  obtain ⟨M,s,b⟩ := covers_iff_flow.mp h
  apply covers_iff_flow.mpr
  refine ⟨M.map (fun e => (j e.1,j e.2)),?_,?_⟩
  · intro p hp
    obtain ⟨e,he,rfl⟩ := Multiset.mem_map.mp hp
    exact edges e.1 e.2 (s e he)
  · intro x
    by_cases rx : x∈Set.range j
    · obtain ⟨v,rfl⟩ := rx
      obtain ⟨outC,inC⟩ := counts_embed j M v
      rw [outC,inC]
      exact (Nat.add_le_add_right (tgt v) _).trans ((b v).trans (Nat.add_le_add_right (src v) _))
    · rw [out_of_range j M rx,outside x rx]
      simp

theorem covers_sum {I : Type} {G : SimpleGraph W} (f : Finset I) (D T : I→W→ℕ)
    (h : ∀i∈f,Covers G (D i) (T i)) : Covers G (∑i∈f,D i) (∑i∈f,T i) := by
  classical
  induction f using Finset.induction_on with
  | empty => simpa using (covers_of_le (G:=G) (D:=(0:W→ℕ)) le_rfl)
  | @insert i f hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact covers_add (h i (by simp)) (ih (fun u hu => h u (by simp [hu])))

def row (v : V) (D : W→ℕ) (z : V×W) := if z.1=v then D z.2 else 0
def col (w : W) (D : V→ℕ) (z : V×W) := if z.2=w then D z.1 else 0

/-- Gather pebbles within each H-fiber and finish along one G-fiber. -/
theorem slice_transfer {G : SimpleGraph V} {H : SimpleGraph W} (D : V×W→ℕ) (n : V→ℕ) (g : V) (h : W)
    (gather : ∀v,Covers H (fun w => D (v,w)) (pile h (n v))) (finish : Covers G n (pile g 1)) :
    Covers (G □ H) D (pile (g,h) 1) := by
  let j (v : V) : W ↪ V×W := ⟨fun x => (v,x),fun _ _ ex => congrArg Prod.snd ex⟩
  have slice (v : V) : Covers (G □ H) (row v (fun w => D (v,w))) (row v (pile h (n v))) := by
    apply covers_embed (j v) (fun u w a => SimpleGraph.boxProd_adj_right.mpr a) (gather v)
    · intro w; change D (v,w) ≤ row v (fun a => D (v,a)) (v,w); simp [row]
    · intro w; change row v (pile h (n v)) (v,w) ≤ pile h (n v) w; simp [row]
    · rintro ⟨u,w⟩ no
      have ne : u≠v := by rintro rfl; exact no ⟨w,rfl⟩
      simp [row,ne]
  have mov := covers_sum Finset.univ _ _ (fun v _ => slice v)
  have st : (∑v,row v (fun w => D (v,w)))=D := by
    funext z; rcases z with ⟨x,y⟩; simp [Finset.sum_apply,row]
  have ed : (∑v,row v (pile h (n v)))=col h n := by
    funext z; rcases z with ⟨x,y⟩; simp [Finset.sum_apply,row,col,pile]
  rw [st,ed] at mov
  apply covers_trans mov
  let i : V ↪ V×W := ⟨fun v => (v,h),fun _ _ ex => congrArg Prod.fst ex⟩
  apply covers_embed i (fun u v a => SimpleGraph.boxProd_adj_left.mpr a) finish
  · intro v; change n v ≤ col h n (v,h); simp [col]
  · intro v; change pile (g,h) 1 (v,h) ≤ pile g 1 v; simp [pile]
  · rintro ⟨x,y⟩ no
    have ne : y≠h := by rintro rfl; exact no ⟨x,rfl⟩
    simp [pile,ne]
end PebblingProgress

namespace PebblingProgress
open OMA.S_opg_pebbling_a_cartesian_product
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem frozen {G : SimpleGraph V} {D T : V→ℕ} (single : ∀u,D u≤1) (h : Covers G D T) : T≤D := by
  obtain ⟨E,tr,c⟩ := h
  have id : E=D := by
    clear c
    induction tr with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨u,v,adj,hu,_⟩ := step
      rw [ih] at hu
      exact False.elim (by have := single u; omega)
  simpa [id] using c

theorem card_le_number {G : SimpleGraph V} (con : G.Connected) : Fintype.card V≤pebblingNumber G := by
  classical
  let r : V := con.nonempty.some
  let D := fun v : V => if v=r then 0 else 1
  have es : D+pile r 1=fun _ => 1 := by funext v; by_cases eq : v=r <;> simp [D,pile,eq]
  have sum := congrArg (fun X : V→ℕ => ∑v,X v) es
  simp only [Pi.add_apply,Finset.sum_add_distrib,pile_sum,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at sum
  by_contra! h
  have cov := cover_at_least (number_solvable con) (D:=D) (by omega) r
  have bad := pile_le.mp (frozen (fun u => by dsimp [D]; split <;> omega) cov)
  simp [D] at bad

theorem integer_packets (size : V→ℕ) (p q : ℕ) (hp : 0<p) (hq : 0<q) (mpos : 0<Fintype.card V)
    (total : p*q+(Fintype.card V-1)*(q-1)≤∑v,size v) : p≤∑v,size v/q := by
  let m := Fintype.card V
  have de : ∑v,size v=q*(∑v,size v/q)+∑v,size v%q := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => (Nat.div_add_mod (size v) q).symm)
  have rem : (∑v,size v%q) ≤ m*(q-1) := by
    have le := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => (Nat.le_pred_of_lt (Nat.mod_lt (size v) hq)))
    simpa [m,smul_eq_mul] using le
  by_contra! small
  have z := Nat.mul_le_mul_left q (show (∑v,size v/q)+1≤p by omega)
  have qm : q-1+1=q := by omega
  have mm : m-1+1=m := by dsimp [m]; omega
  have adj : (m-1)*(q-1)+(q-1)=m*(q-1) := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,mm]
  change p*q+(m-1)*(q-1)≤_ at total
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm q p] at z
  omega

/-- Count the largest possible integer remainders in the fiber argument of
Asplund, Hurlbert and Kenter. -/
theorem product_bound {G : SimpleGraph V} {H : SimpleGraph W} (cg : G.Connected) (ch : H.Connected) :
    pebblingNumber (G □ H) ≤ pebblingNumber G*pebblingNumber H+
      (Fintype.card V-1)*(pebblingNumber H-1) := by
  apply Nat.sInf_le (s:={n | Solvable (G □ H) n})
  intro D total r
  let size := fun v => ∑w,D (v,w)
  let p := pebblingNumber G
  let q := pebblingNumber H
  have vm := Fintype.card_pos_iff.mpr cg.nonempty
  have wm := Fintype.card_pos_iff.mpr ch.nonempty
  have hp : 0<p := lt_of_lt_of_le vm (card_le_number cg)
  have hq : 0<q := lt_of_lt_of_le wm (card_le_number ch)
  have pooled : p≤∑v,size v/q := by
    apply integer_packets size p q hp hq vm
    rw [←total,Fintype.sum_prod_type]
  have solve := slice_transfer D (fun v => size v/q) r.1 r.2
    (fun v => lift_packets (number_solvable ch) r.2 (size v/q) _ (Nat.mul_div_le _ _))
    (cover_at_least (number_solvable cg) pooled r.1)
  obtain ⟨E,tr,goal⟩ := solve
  exact ⟨E,tr,pile_le.mp goal⟩
end PebblingProgress

namespace PebblingProgress
open OMA.S_opg_pebbling_a_cartesian_product
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def contribution (r : V) (D : V → ℕ) (u : V) := if u=r then D u else D u/2
def capacity (r : V) (D : V → ℕ) := ∑u, contribution r D u
def away (r : V) (u : V) := if u=r then 0 else (1:ℕ)
def Dominates (G : SimpleGraph V) (r : V) : Prop := ∀u,u≠r → G.Adj u r

theorem gather_star {G : SimpleGraph V} (D : V→ℕ) (r : V) (dom : Dominates G r) :
    Covers G D (pile r (capacity r D)) := by
  have one (u : V) : Covers G (pile u (D u)) (pile r (contribution r D u)) := by
    by_cases e : u=r
    · subst u; apply covers_of_le; simp [contribution]
    · have h := move_pile (dom u e) (D u/2)
      apply covers_mono h
      · apply pile_le.mpr
        simpa [pile] using Nat.mul_div_le (D u) 2
      · simp [contribution,e]
  have mov := covers_sum Finset.univ _ _ (fun u _ => one u)
  have st : ∑u,pile u (D u)=D := by funext x; simp [Finset.sum_apply,pile]
  have ed : ∑u,pile r (contribution r D u)=pile r (capacity r D) := by
    funext x; by_cases eq : x=r <;> simp [Finset.sum_apply,pile,eq,capacity]
  rwa [st,ed] at mov

theorem swap_cover {G : SimpleGraph V} {H : SimpleGraph W} {D T : V×W→ℕ}
    (h : Covers (H □ G) (D ∘ Prod.swap) (T ∘ Prod.swap)) : Covers (G □ H) D T := by
  let j : W×V ↪ V×W := (Equiv.prodComm W V).toEmbedding
  have edges : ∀u v,(H □ G).Adj u v → (G □ H).Adj (j u) (j v) := by
    rintro ⟨w,v⟩ ⟨w',v'⟩ a
    change (G □ H).Adj (v,w) (v',w')
    simpa [SimpleGraph.boxProd_adj,and_comm,or_comm] using a
  exact covers_embed j edges h (fun _ => le_rfl) (fun _ => le_rfl)
    (fun x no => False.elim (no ⟨x.swap,by cases x; rfl⟩))

private theorem fiber_budget {G : SimpleGraph V} {H : SimpleGraph W} {D : V×W→ℕ} {g : V} {h : W}
    (dg : Dominates G g) (dh : Dominates H h) (fail : ¬Covers (G □ H) D (pile (g,h) 1)) :
    ∀v, capacity h (fun w => D (v,w)) ≤ away g v := by
  let n := fun v => capacity h (fun w => D (v,w))
  have no : capacity g n=0 := by
    by_contra! p
    have finish := covers_mono (gather_star n g dg) le_rfl
      (show pile g 1 ≤ pile g (capacity g n) by apply pile_le.mpr; simp [pile]; omega)
    exact fail (slice_transfer D n g h (fun v => gather_star _ _ dh) finish)
  intro v
  have b := Finset.single_le_sum (f:=contribution g n) (fun u _ => Nat.zero_le _) (Finset.mem_univ v)
  change contribution g n v ≤ capacity g n at b
  rw [no] at b
  change n v ≤ away g v
  by_cases eq : v=g
  · simpa [contribution,away,eq] using b
  · simp [contribution,eq] at b
    simp [away,eq]
    omega

private theorem away_card (r : V) : (∑v,away r v)+1=Fintype.card V := by
  have eq : away r + pile r 1=fun _ => 1 := by funext u; by_cases e : u=r <;> simp [away,pile,e]
  have sum := congrArg (fun X : V→ℕ => ∑v,X v) eq
  simpa only [Pi.add_apply,Finset.sum_add_distrib,pile_sum,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using sum

/-- If each of the two target coordinates is a dominating vertex, placing one
pebble on their pair needs only the order of the product. -/
theorem dominating_pair {G : SimpleGraph V} {H : SimpleGraph W} (D : V×W→ℕ) (g : V) (h : W)
    (dg : Dominates G g) (dh : Dominates H h) (mass : Fintype.card V*Fintype.card W ≤ ∑z,D z) :
    Covers (G □ H) D (pile (g,h) 1) := by
  by_contra fail
  let A := fun v w => contribution h (fun y => D (v,y)) w
  let B := fun v w => contribution g (fun x => D (x,w)) v
  have rows := fiber_budget dg dh fail
  have fail' : ¬ Covers (H □ G) (D ∘ Prod.swap) (pile (h,g) 1) := by
    intro sol
    apply fail
    apply swap_cover
    have eq : (pile (g,h) 1 ∘ Prod.swap)=pile (h,g) 1 := by
      funext ⟨w,v⟩; simp [pile,Function.comp_def,Prod.ext_iff,and_comm]
    rwa [eq]
  have cols := fiber_budget dh dg fail'
  have rtot : ∑v,∑w,A v w ≤ ∑v,away g v := Finset.sum_le_sum (fun v _ => rows v)
  have ctot : ∑v,∑w,B v w ≤ ∑w,away h w := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun w _ => cols w)
  have cell (v : V) (w : W) : D (v,w) ≤ A v w+B v w+away g v*away h w := by
    by_cases e : v=g <;> by_cases f : w=h <;> simp [A,B,contribution,away,e,f] <;> omega
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun v _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun w _ => cell v w))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul] at sum
  rw [Fintype.sum_prod_type] at mass
  have m := away_card g
  have n := away_card h
  rw [←m,←n] at mass
  nlinarith only [mass,sum,rtot,ctot]
end PebblingProgress

namespace PebblingProgress
open OMA.S_opg_pebbling_a_cartesian_product
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem mass_capacity (D : W→ℕ) (h : W) :
    (∑w,D w) ≤ 2*capacity h D+(Fintype.card W-1) := by
  have cmp (w : W) : D w ≤ 2*contribution h D w+away h w := by
    by_cases e : w=h <;> simp [contribution,away,e] <;> omega
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun w _ => cmp w)
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at b
  have ac : (∑w,away h w)+1=Fintype.card W := by
    have eq : away h+pile h 1=fun _ => 1 := by funext u; by_cases e : u=h <;> simp [away,pile,e]
    simpa only [Pi.add_apply,Finset.sum_add_distrib,pile_sum,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using
      congrArg (fun X : W→ℕ => ∑v,X v) eq
  unfold capacity
  omega

/-- A single dominating target coordinate gives a product bound depending on
the size of that factor and the pebbling number of the other factor. -/
theorem one_dominating_bound {G : SimpleGraph V} {H : SimpleGraph W} (D : V×W→ℕ) (g : V) (h : W)
    (cg : G.Connected) (dh : Dominates H h)
    (mass : 2*(pebblingNumber G-1)+Fintype.card V*(Fintype.card W-1)<∑z,D z) :
    Covers (G □ H) D (pile (g,h) 1) := by
  let n := fun v => capacity h (fun w => D (v,w))
  apply slice_transfer D n g h (fun v => gather_star _ _ dh)
  apply cover_at_least (number_solvable cg)
  by_contra! small
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => mass_capacity (fun w => D (v,w)) h)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,smul_eq_mul] at sum
  change (∑v,∑w,D (v,w)) ≤ 2*(∑v,n v)+Fintype.card V*(Fintype.card W-1) at sum
  rw [Fintype.sum_prod_type] at mass
  omega

theorem clique_number (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] :
    pebblingNumber (⊤ : SimpleGraph V)=Fintype.card V := by
  have dom (r : V) : Dominates (⊤ : SimpleGraph V) r := fun _ h => h
  have all : Solvable (⊤ : SimpleGraph V) (Fintype.card V) := by
    intro D total r
    have bound := mass_capacity D r
    have size := Fintype.card_pos (α:=V)
    have pos : 1≤capacity r D := by omega
    obtain ⟨E,tr,c⟩ := gather_star D r (dom r)
    exact ⟨E,tr,pos.trans (pile_le.mp c)⟩
  have con : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  exact le_antisymm (Nat.sInf_le (s:={n | Solvable (⊤ : SimpleGraph V) n}) all) (card_le_number con)

theorem clique_product_order (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Nonempty V] [Nonempty W] : pebblingNumber ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W))=Fintype.card V*Fintype.card W := by
  have cv : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  have cw : (⊤ : SimpleGraph W).Connected := SimpleGraph.connected_top
  apply le_antisymm
  · apply Nat.sInf_le (s:={n | Solvable ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W)) n})
    intro D total r
    obtain ⟨E,tr,le⟩ := dominating_pair D r.1 r.2 (G:=(⊤ : SimpleGraph V)) (H:=(⊤ : SimpleGraph W))
      (fun _ ne => ne) (fun _ ne => ne) total.ge
    exact ⟨E,tr,pile_le.mp le⟩
  · simpa only [Fintype.card_prod] using card_le_number (cv.boxProd cw)
end PebblingProgress

namespace PebblingProgress
open OMA.S_opg_pebbling_a_cartesian_product
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- An extra pebble propagates along an occupied simple path. -/
theorem occupied_path {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (D : V → ℕ) (occ : ∀x∈p.support,1≤D x) (extra : 2≤D u) :
    Covers G D (pile v 2) := by
  induction p generalizing D with
  | nil => exact covers_of_le (pile_le.mpr extra)
  | @cons a b c adj p ih =>
    obtain ⟨tail,apart⟩ := (SimpleGraph.Walk.cons_isPath_iff adj p).mp hp
    let E := Function.update (Function.update D a (D a-2)) b (D b+1)
    have step : PebbleStep G D E := ⟨a,b,adj,extra,rfl⟩
    have old (x : V) (hx : x∈p.support) : 1≤D x := occ x (by simp [hx])
    have floor (x : V) (hx : x∈p.support) : 1≤E x := by
      by_cases xb : x=b
      · subst x; simp [E]
      · have xa : x≠a := by rintro rfl; exact apart hx
        simpa [E,Function.update_of_ne xb,Function.update_of_ne xa] using old x hx
    have eb : 2≤E b := by
      have := old b p.start_mem_support
      simp only [E,Function.update_self]
      omega
    obtain ⟨F,tr,ok⟩ := ih tail E floor eb
    exact ⟨F,(Relation.ReflTransGen.single step).trans tr,ok⟩

private theorem deliver_column {G : SimpleGraph V} (cg : G.Connected) {D : V×W→ℕ}
    (u g : V) (w h : W) (full : ∀x,1≤D (x,w)) (extra : 2≤D (u,w)) :
    Covers (G □ (⊤ : SimpleGraph W)) D (pile (g,h) 1) := by
  let p := (cg u g).some.toPath
  have two := occupied_path p.val p.property (fun x => D (x,w)) (fun x _ => full x) extra
  let j : V ↪ V×W := ⟨fun x => (x,w),fun _ _ ex => congrArg Prod.fst ex⟩
  have send : Covers (G □ (⊤ : SimpleGraph W)) D (pile (g,w) 2) := by
    apply covers_embed j (fun x y a => SimpleGraph.boxProd_adj_left.mpr a) two
    · intro x; exact le_rfl
    · intro x; change pile (g,w) 2 (x,w) ≤ pile g 2 x; simp [pile]
    · rintro ⟨x,y⟩ no
      have ne : y≠w := by rintro rfl; exact no ⟨x,rfl⟩
      simp [pile,ne]
  by_cases eq : w=h
  · subst h
    exact covers_mono send le_rfl (pile_le.mpr (by simp [pile]))
  · exact covers_trans send (move_pile (SimpleGraph.boxProd_adj_right.mpr (show (⊤ : SimpleGraph W).Adj w h from eq)) 1)

/-- One occupied column and a double pebble anywhere suffice for any target in G × K. -/
theorem full_column {G : SimpleGraph V} (cg : G.Connected) {D : V×W→ℕ}
    (g : V) (w h : W) (full : ∀x,1≤D (x,w)) (heavy : ∃z,2≤D z) :
    Covers (G □ (⊤ : SimpleGraph W)) D (pile (g,h) 1) := by
  obtain ⟨⟨u,z⟩,extra⟩ := heavy
  by_cases eq : z=w
  · subst z; exact deliver_column cg u g w h full extra
  · let E := Function.update (Function.update D (u,z) (D (u,z)-2)) (u,w) (D (u,w)+1)
    have step : PebbleStep (G □ (⊤ : SimpleGraph W)) D E :=
      ⟨(u,z),(u,w),SimpleGraph.boxProd_adj_right.mpr eq,extra,rfl⟩
    have occ (x : V) : 1≤E (x,w) := by
      by_cases xu : x=u
      · subst x; simp [E]
      · simpa [E,Function.update_apply,Prod.ext_iff,xu] using full x
    have dbl : 2≤E (u,w) := by
      have := full u
      simp only [E,Function.update_self]
      omega
    obtain ⟨F,tr,ok⟩ := deliver_column cg u g w h occ dbl
    exact ⟨F,(Relation.ReflTransGen.single step).trans tr,ok⟩

end PebblingProgress

namespace PebblingProgress
open OMA.S_opg_pebbling_a_cartesian_product
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private theorem column_count (A : V→ℕ) (u : V) (hu : A u=0) :
    (∑v,A v)≤2*(∑v,A v/2)+(Fintype.card V-1) := by
  have eq : capacity u A = ∑v,A v/2 := by
    apply Finset.sum_congr rfl
    intro v _
    by_cases vu : v=u
    · simp [contribution,vu,hu]
    · simp [contribution,vu]
  simpa only [eq] using mass_capacity A u

private theorem all_light {U : Type} [Fintype U] {A : U→ℕ} (single : ∀u,A u≤1)
    (many : Fintype.card U ≤ ∑u,A u) (x : U) : 1≤A x := by
  classical
  by_contra! h
  have lt : (∑u,A u)<∑_u:U,(1:ℕ) :=
    Finset.sum_lt_sum (fun u _ => single u) ⟨x,Finset.mem_univ _,h⟩
  simp at lt
  omega

theorem large_clique_from_count {G : SimpleGraph V} (cg : G.Connected) {D : V×W→ℕ}
    (g : V) (h : W) (order : Fintype.card V * Fintype.card W ≤ ∑z,D z)
    (threshold : 2*(pebblingNumber G-1)+(Fintype.card V-1)*Fintype.card W < ∑z,D z) :
    Covers (G □ (⊤ : SimpleGraph W)) D (pile (g,h) 1) := by
  by_contra fail
  have heavy : ∃z,2≤D z := by
    by_contra! no
    apply fail
    apply covers_of_le
    exact pile_le.mpr (all_light (fun z => by have := no z; omega) (by simpa using order) (g,h))
  have miss (w : W) : ∃v,D (v,w)=0 := by
    by_contra! all
    exact fail (full_column cg g w h (fun v => Nat.pos_of_ne_zero (all v)) heavy)
  let n := fun v => capacity h (fun w => D (v,w))
  have few : (∑v,n v)<pebblingNumber G := by
    by_contra! enough
    exact fail (slice_transfer D n g h (fun v => gather_star _ _ (fun u ne => ne))
      (cover_at_least (number_solvable cg) enough g))
  have cap (v : V) : (∑w,D (v,w)/2)≤n v := by
    apply Finset.sum_le_sum
    intro w _
    by_cases eq : w=h
    · simpa [contribution,eq] using Nat.div_le_self (D (v,h)) 2
    · simp [contribution,eq]
  have low := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => cap v)
  have bycol (w : W) : (∑v,D (v,w))≤2*(∑v,D (v,w)/2)+(Fintype.card V-1) := by
    obtain ⟨v,hv⟩ := miss w
    exact column_count _ v hv
  have tot := Finset.sum_le_sum (s:=Finset.univ) (fun w _ => bycol w)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,smul_eq_mul] at tot
  rw [Fintype.sum_prod_type,Finset.sum_comm] at threshold
  rw [Finset.sum_comm] at low
  rw [Nat.mul_comm (Fintype.card W)] at tot
  omega

/-- A sufficient clique order for Graham's bound on G × K_n. -/
theorem large_clique {G : SimpleGraph V} (cg : G.Connected) [Nonempty W]
    (threshold : 2*(pebblingNumber G-1)<Fintype.card W*(pebblingNumber G-Fintype.card V+1)) :
    pebblingNumber (G □ (⊤ : SimpleGraph W)) ≤ pebblingNumber G*pebblingNumber (⊤ : SimpleGraph W) := by
  rw [clique_number]
  apply Nat.sInf_le (s:={n | Solvable (G □ (⊤ : SimpleGraph W)) n})
  intro D total r
  let m := Fintype.card V
  let n := Fintype.card W
  let p := pebblingNumber G
  have mp : m≤p := card_le_number cg
  have hm : 0 < m := Fintype.card_pos_iff.mpr cg.nonempty
  have add : (p-m+1)+(m-1)=p := by omega
  have expr := congrArg (fun q : ℕ => q*n) add
  change ((p-m+1)+(m-1))*n=p*n at expr
  rw [Nat.add_mul,Nat.mul_comm (p-m+1)] at expr
  obtain ⟨E,tr,c⟩ := large_clique_from_count cg r.1 r.2 (D:=D)
    (by rw [total]; exact Nat.mul_le_mul_right _ mp)
    (by rw [total]; change 2*(p-1)+(m-1)*n<p*n; change 2*(p-1)<n*(p-m+1) at threshold; omega)
  exact ⟨E,tr,pile_le.mp c⟩

/-- Clique order n ≥ 2π(G)−1 always suffices. -/
theorem clique_ge_twice {G : SimpleGraph V} (cg : G.Connected) [Nonempty W]
    (size : 2*(pebblingNumber G-1)<Fintype.card W) :
    pebblingNumber (G □ (⊤ : SimpleGraph W)) ≤ pebblingNumber G*pebblingNumber (⊤ : SimpleGraph W) := by
  apply large_clique cg
  have one : 1≤pebblingNumber G-Fintype.card V+1 := by omega
  exact size.trans_le (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (Fintype.card W) one)

end PebblingProgress

