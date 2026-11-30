import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.InformationTheory.Hamming
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Integer lower bounds for hypercube saturation

For fixed m ≥ 2 set r = m − 1. The theorem `CubeIntegerGeometry.rounded_lower`
proves an eventual lower bound, up to any positive error, for
sat(Q_d,Q_m) / 2^d. The coefficient is the minimum over positive integers s of
3r/2 + s + r²/(2s). It is 3 when m = 2 and 6 when m = 3. The existence of the
limit remains open.

The definition of hypercube saturation below is copied from the registered
Left to Solve statement, opg-saturation-in-the-hypercube, originally credited
to @pyaf. The high/low split and the count of good directed edges are from
@Air-crypto's desk notes #726587 and #729592. The per-vertex integer
optimization and its proof are by @vick33. The Lean implementation here is
independent of the implementation mentioned in those notes.

References:
* N. Morrison, J. A. Noel and A. Scott, Saturation in the Hypercube and Bootstrap
  Percolation, https://arxiv.org/abs/1408.5488, section 4.1.
* R. Johnson and T. Pinto, Saturated Subgraphs of the Hypercube,
  https://arxiv.org/abs/1406.1766.
* https://lefttosolve.com/p/opg-saturation-in-the-hypercube

Verified with Lean 4.33.1 and the Mathlib revision pinned by Left to Solve.
-/

namespace OMA.S_opg_saturation_in_the_hypercube

open Filter
open scoped Topology

/-- The `d`-dimensional hypercube `Q_d`. -/
def hypercube (d : ℕ) : SimpleGraph (Fin d → Bool) :=
  SimpleGraph.fromRel fun x y => hammingDist x y = 1

/-- `F` is a `(G,H)`-saturated spanning subgraph of `G`. -/
def IsSaturated {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (F : SimpleGraph V) : Prop :=
  F ≤ G ∧ ¬ H.IsContained F ∧
    ∀ u v, G.Adj u v → ¬ F.Adj u v → H.IsContained (F ⊔ SimpleGraph.edge u v)

/-- `sat(G,H)`: the minimum number of edges of a `(G,H)`-saturated graph. -/
noncomputable def sat {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  sInf {k | ∃ F : SimpleGraph V, IsSaturated G H F ∧ F.edgeSet.ncard = k}

end OMA.S_opg_saturation_in_the_hypercube

open Finset
namespace CubeIntegerCharge
/-- A uniform loss bound accounting for the integer number of high neighbors.
R is the required number of witnesses per direction and B any proposed cost
bounded by the integer optimization. G is the observed (possibly deficient)
coverage and S the total charge at this vertex. -/
theorem robust_charge {k R : ℕ} {B S T G : ℝ}
    (hR : 0 < R) (hB : B ≤ 3*R)
    (hopt : ∀ j : ℕ, R < j → 2*B*(j-R) ≤ (j:ℝ)*(2*j-R))
    (hk : (k:ℝ) ≤ S) (hG : G ≤ T) (hr : G ≤ R)
    (hempty : k=0 → T=0)
    (hcs : (k:ℝ)^2 ≤ (k-T)*(2*S-k)) :
    B ≤ S + 18*(R:ℝ)^2*(R-G) := by
  have hRp : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have hkp : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hsp : 0 ≤ S := hkp.trans hk
  have hg := sub_nonneg.mpr hr
  have hpen : 0 ≤ 18*(R:ℝ)^2*(R-G) := by positivity
  by_cases hs : B ≤ S
  · linarith
  have hslow : S < 3*R := (lt_of_not_ge hs).trans_le hB
  by_cases hzero : k = 0
  · have hgt : G ≤ 0 := (hempty hzero) ▸ hG
    have h1 : 1 ≤ (R:ℝ)-G := by linarith
    nlinarith [mul_nonneg (sq_nonneg (R:ℝ)) (sub_nonneg.mpr h1),
      mul_nonneg (show 0 ≤ (R:ℝ) by positivity) (sub_nonneg.mpr hRp)]
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hp : 0 ≤ 2*S-k := by linarith
  have hmul := mul_le_mul_of_nonneg_right (sub_le_sub_left hG (k:ℝ)) hp
  by_cases hkr : R < k
  · have hdist : 1 ≤ (k:ℝ)-R := by
      have h : (R:ℝ)+1 ≤ k := by exact_mod_cast (show R+1 ≤ k by omega)
      linarith
    have hop := hopt k hkr
    have herr : (R-G)*(2*S-k) ≤ (R-G)*(6*R) :=
      mul_le_mul_of_nonneg_left (by linarith) hg
    have hspread := mul_nonneg (show 0 ≤ B-S by linarith) (sub_nonneg.mpr hdist)
    have hlarge : 0 ≤ (18*(R:ℝ)^2-3*R)*(R-G) :=
      mul_nonneg (by nlinarith [sq_nonneg ((R:ℝ)-1)]) hg
    nlinarith
  · have hle : (k:ℝ) ≤ R := by exact_mod_cast (le_of_not_gt hkr)
    have hprod := mul_le_mul_of_nonneg_right (sub_le_sub_right hle G) hp
    have herr := mul_le_mul_of_nonneg_left (show 2*S-k ≤ 6*R by linarith) hg
    have h1 : 1 ≤ 6*(R:ℝ)*(R-G) := by nlinarith [sq_nonneg ((k:ℝ)-1)]
    have hh := mul_nonneg (show 0 ≤ 3*(R:ℝ) by positivity) (sub_nonneg.mpr h1)
    nlinarith

theorem local_charge {ι : Type*} (s : Finset ι) (t c : ι → ℝ)
    (ht : ∀ i ∈ s, t i ≤ 1) (hc : ∀ i ∈ s, 1 ≤ c i)
    (hprod : ∀ i ∈ s, 1 ≤ (1-t i)*(2*c i-1)) :
    (s.card:ℝ)^2 ≤ (s.card - ∑ i ∈ s, t i)*(2*(∑ i ∈ s, c i)-s.card) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r:=fun _ => (1:ℝ)) (f:=fun i => 1-t i) (g:=fun i => 2*c i-1)
    (fun i hi => by have := ht i hi; linarith)
    (fun i hi => by have := hc i hi; linarith)
    (fun i hi => by simpa using hprod i hi)
  simpa only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_sub_distrib,
    ← Finset.mul_sum] using h

/-- A high vertex with l low neighbors and q high neighbors has charge
1+q/(2l) at each low neighbor and coverage q/d there. -/
theorem incidence_charge {d l q : ℝ} (hl : 0 < l) (hq : 0 ≤ q) (hd : l+q ≤ d) :
    1 ≤ (1-q/d)*(2*(1+q/(2*l))-1) := by
  have hdpos : 0 < d := by linarith
  field_simp
  nlinarith [mul_nonneg hq (show 0 ≤ d - (l+q) by linarith)]

end CubeIntegerCharge
namespace CubeIntegerGeometry
open OMA.S_opg_saturation_in_the_hypercube
open Finset SimpleGraph

abbrev Vertex (d : ℕ) := Fin d → Bool

def flip {d : ℕ} (x : Vertex d) (i : Fin d) : Vertex d :=
  fun j => if i = j then !(x j) else x j

@[simp] lemma flip_at {d} (x : Vertex d) (i : Fin d) : flip x i i = !(x i) := by simp [flip]

lemma flip_away {d} (x : Vertex d) {i j : Fin d} (h : i ≠ j) : flip x i j = x j := by simp [flip,h]

@[simp] lemma flip_twice {d} (x : Vertex d) (i : Fin d) : flip (flip x i) i = x := by
  funext j
  by_cases h : i=j <;> simp [flip,h]

lemma flip_comm {d} (x : Vertex d) (i j : Fin d) :
    flip (flip x i) j = flip (flip x j) i := by
  funext k
  by_cases hi : i=k <;> by_cases hj : j=k <;> simp [flip,hi,hj]

@[simp] lemma flip_ne {d} (x : Vertex d) (i : Fin d) : flip x i ≠ x := by
  intro h
  have e := congrFun h i
  simp at e

lemma inj_flip {d} (x : Vertex d) : Function.Injective (flip x) := by
  intro i j h
  by_contra hij
  have e := congrFun h i
  simp [flip,Ne.symm hij] at e

lemma adj_iff {d} (x y : Vertex d) : (hypercube d).Adj x y ↔ ∃ i, flip x i = y := by
  classical
  rw [hypercube, SimpleGraph.fromRel_adj, hammingDist_comm y x, or_self]
  change (x ≠ y ∧ (univ.filter fun j => x j ≠ y j).card = 1) ↔ _
  constructor
  · rintro ⟨_,hc⟩
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
    refine ⟨i,?_⟩
    funext j
    have hm : x j ≠ y j ↔ j = i := by
      simpa using Finset.ext_iff.mp hi j
    by_cases h : i=j
    · subst j
      have hh := hm.mpr rfl
      cases hxi : x i <;> cases hyi : y i <;> simp_all [flip]
    · simpa [flip,h] using (not_iff_not.mpr hm).mpr (Ne.symm h)
  · rintro ⟨i,rfl⟩
    refine ⟨(flip_ne _ _).symm, Finset.card_eq_one.mpr ⟨i,?_⟩⟩
    ext j
    by_cases h : i=j
    · subst j; simp [flip]
    · simp [flip,h,Ne.symm h]

lemma adj_flip {d} (x : Vertex d) (i : Fin d) : (hypercube d).Adj x (flip x i) :=
  (adj_iff _ _).mpr ⟨i,rfl⟩

/-- Opposite edges in an embedded square change the same coordinate. -/
lemma opposite_parallel {d} {x z w : Vertex d} {i : Fin d}
    (hxz : (hypercube d).Adj x z) (hzw : (hypercube d).Adj z w)
    (hyw : (hypercube d).Adj (flip x i) w) (hzy : z ≠ flip x i) (hwx : w ≠ x) :
    w = flip z i := by
  obtain ⟨j,rfl⟩ := (adj_iff _ _).mp hxz
  obtain ⟨k,rfl⟩ := (adj_iff _ _).mp hzw
  obtain ⟨t,ht⟩ := (adj_iff _ _).mp hyw
  have hji : j ≠ i := fun h => hzy (h ▸ rfl)
  have hkj : k ≠ j := by rintro rfl; simp at hwx
  by_contra he
  have hki : k ≠ i := fun h => he (h ▸ rfl)
  have htj : t = j := by
    by_contra h
    have ee := congrFun ht j
    simp [flip,h,hji.symm,hkj] at ee
  subst t
  have ee := congrFun ht k
  simp [flip,hki.symm,hkj.symm] at ee

lemma of_added_away {V : Type*} (F : SimpleGraph V) {x y z u : V}
    (h : (F ⊔ SimpleGraph.edge x y).Adj z u) (hx : z ≠ x) (hy : z ≠ y) :
    F.Adj z u := by
  rcases (SimpleGraph.sup_adj _ _ _ _).mp h with h | he
  · exact h
  · rcases (SimpleGraph.edge_adj _ _ _ _).mp he with ⟨h|h,_⟩
    · exact (hx h.1).elim
    · exact (hy h.1).elim

lemma crosses_added {d m} {F : SimpleGraph (Vertex d)} {x y : Vertex d}
    (hc : ¬(hypercube m).IsContained F) (f : (hypercube m).Copy (F ⊔ SimpleGraph.edge x y)) :
    ∃ a b, (hypercube m).Adj a b ∧ f a=x ∧ f b=y := by
  by_contra! h
  apply hc
  refine ⟨⟨⟨f,?_⟩,f.injective⟩⟩
  intro a b hab
  rcases (SimpleGraph.sup_adj _ _ _ _).mp (f.toHom.map_adj hab) with good | bad
  · exact good
  · rcases (SimpleGraph.edge_adj _ _ _ _).mp bad with ⟨hh|hh,_⟩
    · exact (h a b hab hh.1 hh.2).elim
    · exact (h b a hab.symm hh.2 hh.1).elim

/-- A missing edge in direction i of a saturated graph has at least m-1 distinct
parallel three-edge detours. All three edges of each detour already belong to F. -/
theorem witness_count {d m : ℕ} {F : SimpleGraph (Vertex d)}
    (hF : IsSaturated (hypercube d) (hypercube m) F) (x : Vertex d) (i : Fin d)
    (hmiss : ¬F.Adj x (flip x i)) [DecidableRel F.Adj] :
    m - 1 ≤ ((F.neighborFinset x).filter fun z =>
      F.Adj z (flip z i) ∧ F.Adj (flip x i) (flip z i)).card := by
  classical
  obtain ⟨f⟩ := hF.2.2 x (flip x i) (adj_flip _ _) hmiss
  obtain ⟨a,b,hab,hx,hy⟩ := crosses_added hF.2.1 f
  obtain ⟨u,rfl⟩ := (adj_iff _ _).mp hab
  let src := (univ : Finset (Fin m)).erase u
  have hcard : src.card = m-1 := by simp [src]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun j => f (flip a j))
  · intro j hj
    have hju : j ≠ u := (Finset.mem_erase.mp hj).1
    let z := f (flip a j)
    let w := f (flip (flip a u) j)
    have hzx : z ≠ x := by rw [← hx]; exact f.injective.ne (flip_ne _ _)
    have hzy : z ≠ flip x i := by rw [← hy]; exact f.injective.ne (fun e => hju (inj_flip _ e))
    have hwy : w ≠ flip x i := by rw [← hy]; exact f.injective.ne (flip_ne _ _)
    have hwx : w ≠ x := by
      rw [← hx]
      apply f.injective.ne
      intro hh
      have e := congrFun hh j
      simp [flip,hju.symm] at e
    have hxz : F.Adj x z := by
      apply SimpleGraph.Adj.symm (of_added_away F (x:=x) (y:=flip x i) _ hzx hzy)
      simpa only [SimpleGraph.Copy.toHom_apply, hx] using f.toHom.map_adj (adj_flip a j).symm
    have hyw : F.Adj (flip x i) w := by
      apply SimpleGraph.Adj.symm (of_added_away F (x:=x) (y:=flip x i) _ hwx hwy)
      simpa only [SimpleGraph.Copy.toHom_apply, hy] using f.toHom.map_adj (adj_flip (flip a u) j).symm
    have hzw : F.Adj z w := by
      apply of_added_away F (x:=x) (y:=flip x i) _ hzx hzy
      dsimp [z,w]
      rw [flip_comm a u j]
      exact f.toHom.map_adj (adj_flip _ _)
    have he := opposite_parallel (hF.1 hxz) (hF.1 hzw) (hF.1 hyw) hzy hwx
    rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨hxz, he ▸ hzw, he ▸ hyw⟩
  · intro a ha b hb he
    exact inj_flip _ (f.injective he)

section Counts
variable {d m : ℕ} (F : SimpleGraph (Vertex d)) [DecidableRel F.Adj] (K : ℕ)

def dirs (x : Vertex d) : Finset (Fin d) := univ.filter fun i => F.Adj x (flip x i)
def lowN (x : Vertex d) : Finset (Vertex d) := (F.neighborFinset x).filter fun y => F.degree y ≤ K
def highN (x : Vertex d) : Finset (Vertex d) := (F.neighborFinset x).filter fun y => K < F.degree y
def badLocal (x : Vertex d) : Finset (Fin d) := (lowN F K x).biUnion (dirs F)
def good (x : Vertex d) : Finset (Fin d) := univ.filter fun i =>
  F.degree x ≤ K ∧ F.degree (flip x i) ≤ K ∧ ¬F.Adj x (flip x i) ∧
    i ∉ badLocal F K x ∧ i ∉ badLocal F K (flip x i)

lemma dirs_card (x : Vertex d) : (dirs F x).card ≤ F.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn (flip x)
  · intro i hi
    exact (F.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hi).2
  · exact (inj_flip x).injOn

lemma degree_le (hle : F ≤ hypercube d) (x : Vertex d) : F.degree x ≤ d := by
  have hs : F.neighborFinset x ⊆ univ.image (flip x) := by
    intro y hy
    obtain ⟨i,hi⟩ := (adj_iff _ _).mp (hle ((F.mem_neighborFinset _ _).mp hy))
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  simpa using (Finset.card_le_card hs).trans Finset.card_image_le

lemma low_high (x : Vertex d) : (lowN F K x).card + (highN F K x).card = F.degree x := by
  dsimp [lowN, highN]
  simpa only [not_le, SimpleGraph.card_neighborFinset_eq_degree] using
    Finset.card_filter_add_card_filter_not (s:=F.neighborFinset x) (p:=fun y => F.degree y ≤ K)

lemma badLocal_bound (x : Vertex d) (hx : F.degree x ≤ K) : (badLocal F K x).card ≤ K*K := by
  calc
    _ ≤ ∑ z ∈ lowN F K x, (dirs F z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ lowN F K x, K := Finset.sum_le_sum fun z hz =>
      (dirs_card _ _).trans (Finset.mem_filter.mp hz).2
    _ ≤ K*K := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans ((low_high F K x).le.trans hx))

private def highDirs (z : Vertex d) : Finset (Fin d) := univ.filter fun i =>
  F.Adj z (flip z i) ∧ K < F.degree (flip z i)

private lemma highDirs_card (z : Vertex d) : (highDirs F K z).card ≤ (highN F K z).card := by
  apply Finset.card_le_card_of_injOn (flip z)
  · intro i hi
    obtain ⟨he,hh⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨(F.mem_neighborFinset _ _).mpr he,hh⟩
  · exact (inj_flip z).injOn

/-- For a good direction through x, the m−1 transverse neighbors and their
parallel mates must all be high. -/
theorem local_coverage (hF : IsSaturated (hypercube d) (hypercube m) F) (x : Vertex d) :
    (m-1)*(good F K x).card ≤ ∑ z ∈ highN F K x, (highN F K z).card := by
  classical
  let ss := highN F K x
  have hcount (i) (hi : i ∈ good F K x) :
      m-1 ≤ (ss.filter fun z => i ∈ highDirs F K z).card := by
    obtain ⟨_,_,hmiss,hx,hy⟩ := (Finset.mem_filter.mp hi).2
    apply (witness_count hF x i hmiss).trans
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hzx,hzw,hyw⟩ := Finset.mem_filter.mp hz
    have hzh : K < F.degree z := by
      by_contra! h
      apply hx
      exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨hzx,h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw⟩⟩
    have hwh : K < F.degree (flip z i) := by
      by_contra! h
      apply hy
      refine Finset.mem_biUnion.mpr ⟨flip z i,Finset.mem_filter.mpr
        ⟨(F.mem_neighborFinset _ _).mpr hyw,h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      simpa using hzw.symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzx,hzh⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzw,hwh⟩⟩
  calc
    _ = ∑ _i ∈ good F K x, (m-1) := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ good F K x, (ss.filter fun z => i ∈ highDirs F K z).card :=
      Finset.sum_le_sum hcount
    _ = ∑ z ∈ ss, ((good F K x).filter fun i => i ∈ highDirs F K z).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z hz
      exact (Finset.card_le_card fun _ hi => (Finset.mem_filter.mp hi).2).trans (highDirs_card _ _ _)
end Counts

section Global
variable {d m : ℕ} (F : SimpleGraph (Vertex d)) [DecidableRel F.Adj] (K : ℕ)

def highSet : Finset (Vertex d) := univ.filter fun x => K < F.degree x
def lowSet : Finset (Vertex d) := univ.filter fun x => F.degree x ≤ K
def blocked (x : Vertex d) : Finset (Fin d) :=
  if K < F.degree x then univ else badLocal F K x

lemma vertices_split : (lowSet F K).card + (highSet F K).card = 2^d := by
  simpa only [lowSet, highSet, not_le, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Vertex] using
    Finset.card_filter_add_card_filter_not (s:=univ) (p:=fun x : Vertex d => F.degree x ≤ K)

lemma high_count : (K+1)*(highSet F K).card ≤ 2*F.edgeFinset.card := by
  calc
    _ = ∑ _x ∈ highSet F K, (K+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ highSet F K, F.degree x := Finset.sum_le_sum fun x hx =>
      (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x, F.degree x := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = _ := F.sum_degrees_eq_twice_card_edges

private lemma flip_swap (t : Vertex d → Fin d → ℕ) :
    ∑ x, ∑ i, t (flip x i) i = ∑ x, ∑ i, t x i := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  let sw : Vertex d ≃ Vertex d :=
    ⟨(fun x => flip x i), (fun x => flip x i), (fun _ => flip_twice _ _), (fun _ => flip_twice _ _)⟩
  exact sw.sum_comp (fun x => t x i)

private lemma block_count (x : Vertex d) : (blocked F K x).card ≤ K*K +
    (if K < F.degree x then d else 0) := by
  by_cases h : K < F.degree x
  · simp [blocked,h]
  · simpa [blocked,h] using badLocal_bound F K x (by omega)

lemma all_block_count : ∑ x, (blocked F K x).card ≤ K*K*2^d + d*(highSet F K).card := by
  calc
    _ ≤ ∑ x, (K*K + if K < F.degree x then d else 0) :=
      Finset.sum_le_sum fun x _ => block_count F K x
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [highSet, Vertex, Nat.mul_comm]

lemma good_low : ∑ x, (good F K x).card = ∑ x ∈ lowSet F K, (good F K x).card := by
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro x _ hx
  have h : ¬F.degree x ≤ K := by simpa [lowSet] using hx
  simp [good,h]

/-- Only present edges, high endpoints and low neighbors carrying the same
direction can prevent an ordered edge from being good. -/
lemma good_count : d*2^d ≤ (∑ x ∈ lowSet F K, (good F K x).card) + 2*F.edgeFinset.card +
    2*(K*K*2^d + d*(highSet F K).card) := by
  classical
  let ind := fun (s : Finset (Fin d)) (i : Fin d) => if i ∈ s then 1 else 0
  have sind (s : Finset (Fin d)) : ∑ i, ind s i = s.card := by
    simp [ind]
  have hpoint (x : Vertex d) (i : Fin d) :
      1 ≤ ind (good F K x) i + ind (dirs F x) i + ind (blocked F K x) i +
          ind (blocked F K (flip x i)) i := by
    by_cases hx : K < F.degree x
    · simp [ind,blocked,hx]; omega
    by_cases hy : K < F.degree (flip x i)
    · simp [ind,blocked,hy]
    have hxl : F.degree x ≤ K := by omega
    have hyl : F.degree (flip x i) ≤ K := by omega
    by_cases he : F.Adj x (flip x i) <;> by_cases ha : i ∈ badLocal F K x <;>
      by_cases hb : i ∈ badLocal F K (flip x i) <;>
      simp [ind,blocked,hx,hy,good,dirs,hxl,hyl,he,ha,hb]
  have hall := Finset.sum_le_sum (s := univ) fun x _ =>
    Finset.sum_le_sum (s := univ) fun i _ => hpoint x i
  have hs := flip_swap (d:=d) (fun x i => ind (blocked F K x) i)
  simp only [sind] at hs
  simp only [Finset.sum_add_distrib,sind,hs] at hall
  have he : ∑ x, (dirs F x).card ≤ 2*F.edgeFinset.card :=
    (Finset.sum_le_sum fun x _ => dirs_card F x).trans F.sum_degrees_eq_twice_card_edges.le
  have hb := all_block_count F K
  rw [← good_low]
  simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Fintype.card_fun, Fintype.card_bool, Vertex] at hall
  nlinarith
end Global

section Charge
variable {d m : ℕ} (F : SimpleGraph (Vertex d)) [DecidableRel F.Adj] (K : ℕ)

lemma divide_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (D : ℝ) :
    (∑ i ∈ s, f i / D) = (∑ i ∈ s, f i) / D := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Sum the same incidences first at low vertices, then at high vertices. -/
lemma sum_across (f : Vertex d → ℝ) :
    ∑ x ∈ lowSet F K, ∑ z ∈ highN F K x, f z =
    ∑ z ∈ highSet F K, (lowN F K z).card * f z := by
  classical
  have hh (x) : highN F K x = (highSet F K).filter (F.Adj x) := by
    ext z; simp [highN,highSet,and_comm]
  have hl (z) : lowN F K z = (lowSet F K).filter (fun x => F.Adj x z) := by
    ext x; simp [lowN,lowSet,and_comm, SimpleGraph.adj_comm]
  simp_rw [hh,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  rw [← Finset.sum_filter,← hl,Finset.sum_const,nsmul_eq_mul]

private noncomputable def charge (z : Vertex d) : ℝ :=
  1+(highN F K z).card/(2*((lowN F K z).card:ℝ))
private noncomputable def weight (z : Vertex d) : ℝ := (highN F K z).card / (d:ℝ)

lemma all_charges : ∑ x ∈ lowSet F K, ∑ z ∈ highN F K x, charge F K z ≤ F.edgeFinset.card := by
  classical
  rw [sum_across]
  have hc (z : Vertex d) : ((lowN F K z).card:ℝ) * charge F K z ≤
      (lowN F K z).card + (highN F K z).card/2 := by
    unfold charge
    by_cases hl : (lowN F K z).card=0
    · simp [hl]; positivity
    · have hl' : ((lowN F K z).card:ℝ) ≠ 0 := by exact_mod_cast hl
      field_simp
      linarith
  have hdeg (x) : ((lowN F K x).card:ℝ)+(highN F K x).card = F.degree x :=
    by exact_mod_cast low_high F K x
  have hb := sum_across F K (fun _ => (1:ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hb
  have hlq : ∑ x ∈ lowSet F K, ((highN F K x).card:ℝ) ≤ ∑ x ∈ lowSet F K, (F.degree x:ℝ) :=
    Finset.sum_le_sum fun x _ => by have := hdeg x; linarith [Nat.cast_nonneg (α:=ℝ) (lowN F K x).card]
  have htot : (∑ x ∈ lowSet F K, (F.degree x:ℝ)) + (∑ z ∈ highSet F K, (F.degree z:ℝ)) =
      2*(F.edgeFinset.card:ℝ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s:=univ) (p:=fun x : Vertex d => F.degree x ≤ K)
      (f:=fun x => F.degree x)
    have h := hsplit.trans F.sum_degrees_eq_twice_card_edges
    exact_mod_cast (by simpa [lowSet,highSet] using h :
      (∑ x ∈ lowSet F K, F.degree x) + (∑ x ∈ highSet F K, F.degree x) = 2*F.edgeFinset.card)
  have hhd : (∑ z ∈ highSet F K, ((lowN F K z).card:ℝ)) +
      (∑ z ∈ highSet F K, ((highN F K z).card:ℝ)) = ∑ z ∈ highSet F K, (F.degree z:ℝ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun z _ => hdeg z
  have hh := Finset.sum_le_sum (s:=highSet F K) fun z _ => hc z
  simp only [Finset.sum_add_distrib,divide_sum] at hh
  linarith

theorem vertex_charge {r : ℕ} (hr : 0 < r) (hm : m-1 = r) (hd : 0 < d)
    (hF : IsSaturated (hypercube d) (hypercube m) F) {B : ℝ} (hB : B ≤ 3*r)
    (hopt : ∀ j : ℕ, r < j → 2*B*(j-r) ≤ (j:ℝ)*(2*j-r))
    {x : Vertex d} (hx : F.degree x ≤ K) :
    B ≤ (∑ z ∈ highN F K x, charge F K z) +
      18*(r:ℝ)^3*(1-(good F K x).card/(d:ℝ)) := by
  classical
  let s := highN F K x
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hpos (z) (hz : z ∈ s) : 0 < ((lowN F K z).card:ℝ) := by
    have hxz : x ∈ lowN F K z := Finset.mem_filter.mpr
      ⟨(F.mem_neighborFinset _ _).mpr ((F.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hz).1).symm,hx⟩
    exact_mod_cast Finset.card_pos.mpr ⟨x,hxz⟩
  have hsplit (z) : ((lowN F K z).card:ℝ) + (highN F K z).card ≤ d := by
    exact_mod_cast (low_high F K z).le.trans (degree_le F hF.1 z)
  have ht (z) (_ : z ∈ s) : weight F K z ≤ 1 := by
    rw [weight,div_le_one hdp]
    have := hsplit z; linarith [Nat.cast_nonneg (α:=ℝ) (lowN F K z).card]
  have hc (z) (_ : z ∈ s) : 1 ≤ charge F K z := by unfold charge; exact le_add_of_nonneg_right (by positivity)
  have hp (z) (hz : z ∈ s) :
      1 ≤ (1-weight F K z)*(2*charge F K z-1) :=
    CubeIntegerCharge.incidence_charge (hpos z hz) (Nat.cast_nonneg _) (hsplit z)
  have hcs := CubeIntegerCharge.local_charge s _ _ ht hc hp
  have hk : (s.card:ℝ) ≤ ∑ z ∈ s, charge F K z := by
    simpa using Finset.sum_le_sum hc
  have hg : (r:ℝ)*(good F K x).card/(d:ℝ) ≤ ∑ z ∈ s, weight F K z := by
    simp only [weight, divide_sum]
    apply div_le_div_of_nonneg_right _ hdp.le
    exact_mod_cast (hm ▸ local_coverage F K hF x)
  have hgd : (good F K x).card ≤ d := (Finset.card_le_univ _).trans (by simp)
  have hg' : (r:ℝ)*(good F K x).card/(d:ℝ) ≤ r := by
    rw [div_le_iff₀ hdp]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hgd) (Nat.cast_nonneg _)
  have hempty : s.card=0 → ∑ z ∈ s, weight F K z = 0 := by intro h; simp [Finset.card_eq_zero.mp h]
  have hh := CubeIntegerCharge.robust_charge hr hB hopt hk hg hg' hempty hcs
  dsimp [s] at hh
  convert hh using 1; ring
end Charge

section FiniteBound
lemma finite_algebra {D B N L H C G E T : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hL : L+H=N) (hg : D*N ≤ G+2*E+2*(T*N+D*H))
    (hs : B*L ≤ E+C*(L-G/D)) :
    D*B*N ≤ D*E + D*(B+C)*H + 2*C*(E+T*N) := by
  have hs' := mul_le_mul_of_nonneg_left hs hD.le
  have hcancel : D*(E+C*(L-G/D)) = D*E+C*(D*L-G) := by field_simp
  rw [hcancel] at hs'
  subst N
  nlinarith [mul_nonneg hC (sub_nonneg.mpr hg)]

/-- A finite-dimensional inequality before K and d tend to infinity. -/
theorem finite_bound {d m r : ℕ} (F : SimpleGraph (Vertex d)) [DecidableRel F.Adj]
    (K : ℕ) (hr : 0 < r) (hm : m-1 = r) (hd : 0 < d)
    (hF : IsSaturated (hypercube d) (hypercube m) F) {B : ℝ} (hB : B ≤ 3*r)
    (hopt : ∀ j : ℕ, r < j → 2*B*(j-r) ≤ (j:ℝ)*(2*j-r)) :
    (d:ℝ)*B*2^d ≤ d*F.edgeFinset.card +
      d*(B+18*(r:ℝ)^3)*(highSet F K).card +
      36*(r:ℝ)^3*(F.edgeFinset.card + (K:ℝ)^2*2^d) := by
  classical
  have hh := Finset.sum_le_sum (s:=lowSet F K) fun x hx =>
    vertex_charge F K hr hm hd hF hB hopt (x:=x) (Finset.mem_filter.mp hx).2
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_sub_distrib,divide_sum,mul_one] at hh
  have he := all_charges F K
  have hL : ((lowSet F K).card:ℝ)+(highSet F K).card = 2^d := by exact_mod_cast vertices_split F K
  have hg : (d:ℝ)*2^d ≤ (∑ x ∈ lowSet F K, ((good F K x).card:ℝ)) +
      2*F.edgeFinset.card+2*((K:ℝ)^2*2^d+d*(highSet F K).card) := by
    exact_mod_cast (by simpa [pow_two] using good_count F K)
  have hfin := finite_algebra (D:=(d:ℝ)) (B:=B) (C:=18*(r:ℝ)^3)
    (by exact_mod_cast hd) (by positivity) hL hg (by linarith)
  linarith

lemma exists_saturated_min {d m : ℕ} (hm : 0 < m) :
    ∃ F : SimpleGraph (Vertex d), IsSaturated (hypercube d) (hypercube m) F ∧
      F.edgeSet.ncard = sat (hypercube d) (hypercube m) := by
  classical
  let S := {F : SimpleGraph (Vertex d) | F ≤ hypercube d ∧ ¬(hypercube m).IsContained F}
  have hbot : (⊥ : SimpleGraph (Vertex d)) ∈ S := by
    refine ⟨bot_le,?_⟩
    rintro ⟨f⟩
    exact f.toHom.map_adj (adj_flip (fun _ : Fin m => false) ⟨0,hm⟩)
  obtain ⟨F,hF,hmax⟩ := (Set.toFinite S).exists_maximal ⟨⊥,hbot⟩
  have hsat : IsSaturated (hypercube d) (hypercube m) F := by
    refine ⟨hF.1,hF.2,?_⟩
    intro x y ha hn
    by_contra hc
    have he : SimpleGraph.edge x y ≤ hypercube d := (SimpleGraph.edge_le_iff _).mpr (Or.inr ha)
    have hr : F ⊔ SimpleGraph.edge x y ≤ F := hmax
      (show F ⊔ SimpleGraph.edge x y ∈ S from ⟨sup_le hF.1 he,hc⟩) le_sup_left
    exact hn (hr (Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,ha.ne⟩)))
  exact Nat.sInf_mem (show Set.Nonempty
    {k : ℕ | ∃ F : SimpleGraph (Vertex d), IsSaturated (hypercube d) (hypercube m) F ∧
      F.edgeSet.ncard = k} from ⟨_,F,hsat,rfl⟩)
end FiniteBound

section Asymptotic
open Filter

private lemma error_bound {B C E N H D K η : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hN : 0 < N) (hD : 0 < D) (hK : 0 ≤ K) (hη : 0 < η)
    (hcap : (K+1)*H ≤ 2*E)
    (h1 : 2*B*(B+C) ≤ η*(K+1)) (h2 : 2*C*(B+K^2) ≤ η*D)
    (hf : D*B*N ≤ D*E + D*(B+C)*H + 2*C*(E+K^2*N)) :
    B-2*η ≤ E/N := by
  rw [le_div_iff₀ hN]
  by_contra! h
  have hen : E ≤ B*N := by nlinarith [mul_pos hη hN]
  have hbc : 0 ≤ B+C := by linarith
  have hhigh : (B+C)*H ≤ η*N := by
    apply le_of_mul_le_mul_left (a:=(K+1)) _ (by linarith)
    calc
      (K+1)*((B+C)*H) = (B+C)*((K+1)*H) := by ring
      _ ≤ (B+C)*(2*E) := mul_le_mul_of_nonneg_left hcap hbc
      _ ≤ (B+C)*(2*(B*N)) := mul_le_mul_of_nonneg_left (by linarith) hbc
      _ = (2*B*(B+C))*N := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h1 hN.le]
  have hedge : 2*C*(E+K^2*N) ≤ η*D*N := by
    calc
      _ ≤ 2*C*(B*N+K^2*N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2*C*(B+K^2))*N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hN.le
  nlinarith [mul_le_mul_of_nonneg_left hhigh hD.le, mul_lt_mul_of_pos_left h hD]

/-- Every permissible rounded charge is an asymptotic lower bound on the
saturation density. This statement also applies to unbounded density sequences. -/
theorem eventually_density_lower {m r : ℕ} (hr : 0 < r) (hm : m-1=r)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : B ≤ 3*r)
    (hopt : ∀ j : ℕ, r < j → 2*B*(j-r) ≤ (j:ℝ)*(2*j-r)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, B-ε ≤ (sat (hypercube d) (hypercube m):ℝ)/2^d := by
  classical
  let C : ℝ := 18*(r:ℝ)^3
  let η := ε/2
  have hη : 0 < η := by dsimp [η]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (2*B*(B+C)/η)
  obtain ⟨D,hD⟩ := exists_nat_gt (2*C*(B+(K:ℝ)^2)/η)
  filter_upwards [Filter.eventually_ge_atTop (max 1 D)] with d hd
  have hdpos : 0 < d := by omega
  have hdd : (D:ℝ) ≤ d := by exact_mod_cast (show D ≤ d by omega)
  obtain ⟨F,hF,he⟩ := exists_saturated_min (d:=d) (m:=m) (by omega)
  have hcard : F.edgeFinset.card = sat (hypercube d) (hypercube m) := by
    rw [← he]
    exact (Set.ncard_eq_toFinset_card' _).symm
  have hcap : ((K:ℝ)+1)*(highSet F K).card ≤ 2*F.edgeFinset.card :=
    by exact_mod_cast high_count F K
  have hfirst : 2*B*(B+C) ≤ η*((K:ℝ)+1) := by
    have := (div_lt_iff₀ hη).mp hK
    nlinarith
  have hsecond : 2*C*(B+(K:ℝ)^2) ≤ η*(d:ℝ) := by
    have := (div_lt_iff₀ hη).mp hD
    nlinarith [mul_le_mul_of_nonneg_left hdd hη.le]
  have hfin := finite_bound F K hr hm hdpos hF hB hopt
  have hs := error_bound hB0 hC (N:=(2:ℝ)^d) (by positivity) (by exact_mod_cast hdpos)
    (by positivity : 0 ≤ (K:ℝ)) hη hcap hfirst hsecond (by dsimp [C]; linarith)
  rw [hcard] at hs
  dsimp [η] at hs
  linarith

theorem squares {ε : ℝ} (hε : 0 < ε) : ∀ᶠ d : ℕ in atTop,
    3-ε ≤ (sat (hypercube d) (hypercube 2):ℝ)/2^d := by
  apply eventually_density_lower (r:=1) (by decide) (by decide) (by norm_num) (by norm_num) _ hε
  intro j hj
  have hh : (2:ℝ) ≤ j := by exact_mod_cast hj
  norm_num
  nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-2 by linarith) (show 0 ≤ 2*(j:ℝ)-3 by linarith)]

theorem cubes {ε : ℝ} (hε : 0 < ε) : ∀ᶠ d : ℕ in atTop,
    6-ε ≤ (sat (hypercube d) (hypercube 3):ℝ)/2^d := by
  apply eventually_density_lower (r:=2) (by decide) (by decide) (by norm_num) (by norm_num) _ hε
  intro j hj
  obtain he | he := eq_or_ne j 3
  · subst j; norm_num
  · have hh : (4:ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
    norm_num
    nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-3 by linarith) (show 0 ≤ (j:ℝ)-4 by linarith)]
end Asymptotic

section Rounded
open Filter

/-- The minimum of 3r/2+s+r²/(2s) on positive integral s. The finite
interval 1 through r+1 contains its minimizer for every positive r. -/
noncomputable def rounded (r : ℕ) : ℝ :=
  (univ : Finset (Fin (r+1))).inf' univ_nonempty
    (fun j => 3*(r:ℝ)/2 + ((j.val:ℝ)+1) + (r:ℝ)^2/(2*((j.val:ℝ)+1)))

lemma rounded_le {r s : ℕ} (hs : 0 < s) (hsr : s ≤ r+1) :
    rounded r ≤ 3*(r:ℝ)/2+s+(r:ℝ)^2/(2*s) := by
  let j : Fin (r+1) := ⟨s-1,by omega⟩
  have hj : (j.val:ℝ)+1 = s := by exact_mod_cast (show j.val+1=s by dsimp [j]; omega)
  calc
    rounded r ≤ 3*(r:ℝ)/2 + ((j.val:ℝ)+1) + (r:ℝ)^2/(2*((j.val:ℝ)+1)) :=
      Finset.inf'_le _ (Finset.mem_univ j)
    _ = _ := by rw [hj]

lemma rounded_le_three {r : ℕ} (hr : 0 < r) : rounded r ≤ 3*(r:ℝ) := by
  have h := rounded_le (r:=r) (s:=r) hr (by omega)
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  calc
    rounded r ≤ _ := h
    _ = _ := by field_simp; ring

lemma rounded_opt {r j : ℕ} (hr : 0 < r) (hj : r < j) :
    2*rounded r*((j:ℝ)-r) ≤ (j:ℝ)*(2*j-r) := by
  have hdist : 0 < (j:ℝ)-r := sub_pos.mpr (by exact_mod_cast hj)
  by_cases h : j-r ≤ r+1
  · have hsub : ((j-r:ℕ):ℝ) = (j:ℝ)-r := Nat.cast_sub hj.le
    have h0 := rounded_le (r:=r) (s:=j-r) (by omega) h
    rw [hsub] at h0
    have hn : rounded r - (3*(r:ℝ)/2+(j-r)) ≤ (r:ℝ)^2/(2*(j-r)) := by linarith
    have h1 := (le_div_iff₀ (by positivity : 0 < 2*((j:ℝ)-r))).mp hn
    nlinarith
  · have hjr : 2*(r:ℝ) ≤ j := by exact_mod_cast (show 2*r ≤ j by omega)
    have hh := mul_le_mul_of_nonneg_right (rounded_le_three hr) hdist.le
    nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-2*r by linarith)
      (show 0 ≤ 2*(j:ℝ)-3*r by linarith)]

theorem rounded_lower {m r : ℕ} (hr : 0 < r) (hm : m-1=r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, rounded r - ε ≤ (sat (hypercube d) (hypercube m):ℝ)/2^d := by
  apply eventually_density_lower hr hm _ (rounded_le_three hr) (fun _ hj => rounded_opt hr hj) hε
  exact Finset.le_inf' _ _ fun j _ => by positivity

theorem strict_improvement {r : ℕ} (_hr : 0 < r) :
    (3/2+Real.sqrt 2)*(r:ℝ) < rounded r := by
  apply (Finset.lt_inf'_iff _).mpr
  intro j _
  let s : ℕ := j.val+1
  have hs : 0 < (s:ℝ) := by dsimp [s]; positivity
  have hne : (r:ℝ) ≠ Real.sqrt 2 * s := by
    intro he
    apply irrational_sqrt_two
    refine ⟨(r:ℚ)/s,?_⟩
    push_cast
    exact (div_eq_iff hs.ne').mpr he
  have he : ((r:ℝ)-Real.sqrt 2*s)^2 =
      (r:ℝ)^2-2*Real.sqrt 2*r*s+2*(s:ℝ)^2 := by
    nlinarith [congrArg (fun t : ℝ => t*(s:ℝ)^2) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  rw [he] at hp
  have : (3/2+Real.sqrt 2)*(r:ℝ) - (3*(r:ℝ)/2+s) < (r:ℝ)^2 / (2*s) :=
    (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
  have hcast : (s:ℝ) = (j.val:ℝ)+1 := by simp [s]
  rw [hcast] at this
  linarith
end Rounded

end CubeIntegerGeometry

#print axioms CubeIntegerGeometry.rounded_lower
#print axioms CubeIntegerGeometry.strict_improvement
#print axioms CubeIntegerGeometry.squares
#print axioms CubeIntegerGeometry.cubes
