import Mathlib

/-!
# A244266: Positive integers n such that all those prime(n+i) + prime(n+j) (i,j = 0..7) are squarefree.

Source: https://oeis.org/A244266
Credit: @K0-3A

The entry (by Zhi-Wei Sun, Jun 24 2014) records the conjecture:

  For any integer `m > 0`, there are infinitely many positive integers `n` such that all those
  `prime(n+i) + prime(n+j)` (`i, j = 0, ..., m`) are squarefree.

The sequence itself is the case `m = 7`.

Conventions.
* `prime k` is the `k`-th prime with OEIS indexing, `prime 1 = 2` (A000040). Mathlib's
  `Nat.nth Nat.Prime` is indexed from `0`, so `prime k = Nat.nth Nat.Prime (k - 1)`; `n` ranges over
  positive integers, so `n + i - 1` never truncates.
* `i` and `j` range independently over `0, ..., m`, as the comment says, so the pairs with `i = j`
  (the sums `2 * prime (n + i)`) are included. The entry's Mathematica program only tests pairs with
  `i < j`. The two readings differ only at `n = 1` (where `2 + 2 = 4` is not squarefree): for
  `n ≥ 2` every `prime (n + i)` is odd, so `2 * prime (n + i)` is squarefree. Whether infinitely many
  `n` qualify is therefore the same under both readings.
* The program's extra filter (all eight primes in the same class mod 4) does not change the set: a
  prime `≡ 1` and a prime `≡ 3 (mod 4)` sum to a multiple of `4`.
-/

namespace OMA.S_oeis_a244266

/-- `prime k`: the `k`-th prime, with `prime 1 = 2` (OEIS A000040). -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- Zhi-Wei Sun's conjecture in OEIS A244266: for every `m > 0` there are infinitely many positive
integers `n` such that `prime (n + i) + prime (n + j)` is squarefree for all `i, j ∈ {0, ..., m}`. -/
def Sun : Prop :=
    ∀ m : ℕ, 0 < m →
      {n : ℕ | 0 < n ∧ ∀ i ≤ m, ∀ j ≤ m, Squarefree (prime (n + i) + prime (n + j))}.Infinite

end OMA.S_oeis_a244266
/-!
Credit: @vick33, Codex. Source: https://oeis.org/A244266.
Squarefree sums in arbitrarily long runs of consecutive primes.
The finite pattern uses scaled powers of two as prime targets. Off-diagonal
midpoints form disjoint squarefree targets. Each unwanted prime position u is
excluded by choosing n+u congruent to a large q modulo q².

H1 is a fixed-local-data extension of estimates (2.19)–(2.23) in Baker and
Pollack, https://doi.org/10.4171/rmi/956. H2 is finite pattern construction.
A pinned companion proves the target using H1 alone, including all of H2's
arithmetic. The prime-index extraction below is by a parallel Codex GPT-6.2
Sol worker. The desk notes of @perturbedmuffin proposed the sieve approach.
-/

namespace OMA.R_oeis_a244266_R1

open Finset

/-- Prime and squarefree linear shifts with finitely prescribed local residues. -/
def H1 : Prop :=
  ∀ t : ℕ, 1 < t → ∃ k : ℕ, 0 < k ∧ ∀ H T : Finset ℕ, k ≤ H.card →
    Disjoint H T → ∀ v : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → (∀ h ∈ H, ¬p ∣ v p+h) ∧ (∀ z ∈ T, ¬p^2 ∣ v p+z)) →
    ∀ F X : ℕ, ∃ n : ℕ, X < n ∧ (∀ p : ℕ, p.Prime → p ≤ F → n ≡ v p [MOD p^2]) ∧
      t ≤ (H.filter (fun h => (n+h).Prime)).card ∧ ∀ z ∈ T, Squarefree (n+z)

/-- A finite family of prime offsets, test offsets, and intended local residues.
Away from the prime offsets the residue choice marks a proper divisor.
Every distinct pair of prime offsets has an even midpoint in T. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ (H T : Finset ℕ) (D F : ℕ) (v : ℕ → ℕ),
    k ≤ H.card ∧ Disjoint H T ∧
    (∀ p : ℕ, p.Prime → (∀ h ∈ H, ¬p ∣ v p+h) ∧ (∀ z ∈ T, ¬p^2 ∣ v p+z)) ∧
    (∀ h ∈ H, h ≤ D ∧ 4 ∣ h) ∧
    (∀ u ≤ D, u ∉ H → ∃ q : ℕ, q.Prime ∧ q ≤ F ∧ q ∣ v q+u) ∧
    (∀ a ∈ H, ∀ b ∈ H, a ≠ b → ∃ z ∈ T, a+b=2*z ∧ 2 ∣ z)

private theorem count_window {a b : ℕ} (hab : a ≤ b) :
    Nat.count Nat.Prime (b+1) =
      Nat.count Nat.Prime a + ((Finset.Icc a b).filter Nat.Prime).card := by
  let L := (Finset.range a).filter Nat.Prime
  let R := (Finset.Icc a b).filter Nat.Prime
  have split : (Finset.range (b+1)).filter Nat.Prime = L ∪ R := by
    ext x
    simp only [L,R,Finset.mem_filter,Finset.mem_union,Finset.mem_range,Finset.mem_Icc]
    constructor
    · rintro ⟨hx,hp⟩
      rcases lt_or_ge x a with h|h
      · exact Or.inl ⟨h,hp⟩
      · exact Or.inr ⟨⟨h,by omega⟩,hp⟩
    · rintro (⟨hx,hp⟩|⟨⟨_,hx⟩,hp⟩) <;> exact ⟨by omega,hp⟩
  have disjoint : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro x hL hR
    simp only [L,R,Finset.mem_filter,Finset.mem_range,Finset.mem_Icc] at hL hR
    omega
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range,split,
    Finset.card_union_of_disjoint disjoint]

/-- At least `m+1` primes in the closed interval produce a consecutive block
of that many ranked primes, starting at rank `count Prime a + 1`. -/
theorem consecutive_primes_of_card {a b m : ℕ}
    (h : m+1 ≤ ((Finset.Icc a b).filter Nat.Prime).card) :
    ∃ n : ℕ, 0 < n ∧ (∀ i ≤ m, a ≤ Nat.nth Nat.Prime (n+i-1) ∧ Nat.nth Nat.Prime (n+i-1) ≤ b) ∧
      ∀ L, Nat.nth Nat.Prime L < a → L < n := by
  have hab : a ≤ b := by
    by_contra! hbad
    have empty : Finset.Icc a b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have := Finset.mem_Icc.mp hx
      omega
    simp [empty] at h
  have counted := count_window hab
  refine ⟨Nat.count Nat.Prime a+1,by omega,?_,?_⟩
  · intro i hi
    have leIndex : Nat.count Nat.Prime a ≤ (Nat.count Nat.Prime a+1)+i-1 := by omega
    have ltIndex : (Nat.count Nat.Prime a+1)+i-1 < Nat.count Nat.Prime (b+1) := by omega
    exact ⟨(Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp leIndex,
      Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count ltIndex)⟩
  · intro L hL
    have : L < Nat.count Nat.Prime a := by
      by_contra! hge
      exact (not_le_of_gt hL) ((Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp hge)
    omega

theorem main : H1 → H2 → OMA.S_oeis_a244266.Sun := by
  intro sieve shape m hm
  obtain ⟨k,hk,hit⟩ := sieve (m+1) (by omega)
  obtain ⟨H,T,D,F,v,hkH,hdis,hv,hH,hmark,hmid⟩ := shape k hk
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨n,hn,hr,hcard,hs⟩ := hit H T hkH hdis v hv F (Nat.nth Nat.Prime L+F+3)
  let Q := H.filter (fun h => (n+h).Prime)
  have hsub : Q.image (fun h => n+h) ⊆ (Icc n (n+D)).filter Nat.Prime := by
    intro x hx
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,Nat.add_le_add_left (hH h (mem_filter.mp hh).1).1 n⟩,(mem_filter.mp hh).2⟩
  have hc := card_le_card hsub
  rw [card_image_of_injective _ (fun {_ _} hh => Nat.add_left_cancel hh)] at hc
  obtain ⟨l,hl,hrank,hL⟩ := consecutive_primes_of_card (hcard.trans hc)
  have locate (i : ℕ) (hi : i ≤ m) : ∃ h ∈ H, OMA.S_oeis_a244266.prime (l+i)=n+h := by
    let x := Nat.nth Nat.Prime (l+i-1)
    have hx : x.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hb : n ≤ x ∧ x ≤ n+D := hrank i hi
    let u := x-n
    have hu : n+u=x := by dsimp [u]; omega
    refine ⟨u,?_,hu.symm⟩
    by_contra hnH
    obtain ⟨q,hq,hqF,hd⟩ := hmark u (by dsimp [u]; omega) hnH
    have congr := ((hr q hq hqF).of_dvd (dvd_pow_self q (by decide : 2≠0))).add_right u
    have hh : q ∣ x := by rwa [← hu,Nat.ModEq.dvd_iff congr (dvd_refl q)]
    rcases (Nat.dvd_prime hx).mp hh with hh|hh
    · exact hq.ne_one hh
    · omega
  refine ⟨l,⟨hl,?_⟩,hL L (by omega)⟩
  intro i hi j hj
  obtain ⟨a,ha,e₁⟩ := locate i hi
  obtain ⟨b,hb,e₂⟩ := locate j hj
  have hp : (n+a).Prime := e₁ ▸ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hnodd : ¬2 ∣ n+a := fun hd => (by omega : n+a≠2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  rw [e₁,e₂]
  by_cases he : a=b
  · subst b
    rw [← two_mul,squarefree_mul_iff]
    exact ⟨Nat.prime_two.prime.irreducible.isRelPrime_iff_not_dvd.mpr hnodd,Nat.prime_two.squarefree,hp.squarefree⟩
  · obtain ⟨z,hz,hzsum,hze⟩ := hmid a ha b hb he
    have hna := (hH a ha).2
    have hzodd : ¬2 ∣ n+z := by omega
    rw [show (n+a)+(n+b)=2*(n+z) by omega,squarefree_mul_iff]
    exact ⟨Nat.prime_two.prime.irreducible.isRelPrime_iff_not_dvd.mpr hzodd,Nat.prime_two.squarefree,hs z hz⟩

end OMA.R_oeis_a244266_R1

namespace PairSquare
open Finset

def edges (k B : ℕ) : Finset ℕ := (range k).image (fun i => 4 * B * 2^i)

def mids (k B : ℕ) : Finset ℕ :=
  (((range k) ×ˢ (range k)).filter (fun ij => ij.1  <  ij.2)).image
    (fun ij => 2 * B * (2^ij.1 + 2^ij.2))

theorem edge_card {k B : ℕ} (hB : 0  <  B) : (edges k B).card = k := by
  unfold edges
  rw [card_image_of_injective, card_range]
  intro i j h
  have he : (2:ℕ)^i = 2^j := Nat.eq_of_mul_eq_mul_left (by positivity : 0  <  4*B) h
  exact Nat.pow_right_injective (by decide : 2  ≤  2) he

theorem mid_card (k B : ℕ) : (mids k B).card  ≤  k*k := by
  unfold mids
  exact (card_image_le.trans (card_filter_le _ _)).trans (by simp)

theorem no_mid_power {i j u : ℕ} (hij : i  <  j) : 2^i + 2^j ≠ 2 * 2^u := by
  have hij' : (2:ℕ)^i  <  2^j := Nat.pow_lt_pow_right (by decide) hij
  by_cases hu : u  <  j
  · have h := Nat.pow_le_pow_right (by decide : 0  <  2) (show u+1  ≤  j by omega)
    rw [pow_succ] at h
    have := Nat.two_pow_pos i
    omega
  · have := Nat.pow_le_pow_right (by decide : 0  <  2) (show j  ≤  u by omega)
    omega

theorem disjoint_shifts {k B : ℕ} (hB : 0  <  B) : Disjoint (edges k B) (mids k B) := by
  rw [Finset.disjoint_left]
  intro x hx ht
  obtain ⟨u, _, rfl⟩ := mem_image.mp hx
  obtain ⟨⟨i,j⟩, hij, he⟩ := mem_image.mp ht
  have hij' : i < j := (mem_filter.mp hij).2
  apply no_mid_power (u:=u) hij'
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2*B)
  simpa only [show 2*B*(2*2^u)=4*B*2^u by ring] using he

theorem mid_mem {i j k B : ℕ} (hi : i < k) (hj : j < k) (hne : i≠j) :
    2*B*(2^i+2^j) ∈ mids k B := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,h⟩,rfl⟩
  · exact mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hj,mem_range.mpr hi⟩,h⟩,by simp [Nat.add_comm]⟩

/-- A residue for the translating integer, at a single prime. -/
def LocalOK (H T : Finset ℕ) (p v : ℕ) : Prop :=
  (∀ h ∈ H, ¬p ∣ v+h) ∧ (∀ z ∈ T, ¬p^2 ∣ v+z)

theorem large_local {C : Finset ℕ} {p : ℕ} (hp : p.Prime) (hc : C.card  <  p) :
    ∃ v : ℕ, ∀ h ∈ C, ¬p ∣ v+h := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let D := C.image (fun z : ℕ => -(z : ZMod p))
  have hd : D.card  <  (Finset.univ : Finset (ZMod p)).card := by
    simpa [D, ZMod.card] using (card_image_le (s:=C) (f:=fun z : ℕ => -(z : ZMod p))).trans_lt hc
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card hd
  refine ⟨v.val, fun h hh bad => hv (mem_image.mpr ⟨h,hh,?_⟩)⟩
  have he : ((v.val+h : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr bad
  push_cast at he
  have hvh : v + ↑h = 0 := by simpa using he
  exact (eq_neg_of_add_eq_zero_left hvh).symm

theorem compatible {k : ℕ} : ∀ p : ℕ, p.Prime →
    ∃ v, LocalOK (edges k (k+k*k+2).factorial) (mids k (k+k*k+2).factorial) p v := by
  let K := k+k*k+2
  let B := K.factorial
  intro p hp
  by_cases h : p ≤ K
  · have hd : p ∣ B := Nat.dvd_factorial hp.pos h
    refine ⟨1, ?_, ?_⟩
    · intro z hz hb
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      have hz : p ∣ 4*B*2^i := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
      exact hp.not_dvd_one ((Nat.dvd_add_left hz).mp hb)
    · intro z hz hb
      obtain ⟨⟨i,j⟩, _, rfl⟩ := mem_image.mp hz
      have hz : p ∣ 2*B*(2^i+2^j) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
      exact hp.not_dvd_one ((Nat.dvd_add_left hz).mp ((dvd_pow_self p (by decide : 2≠0)).trans hb))
  · have hc : ((edges k B) ∪ (mids k B)).card  <  p := by
      have ha := card_union_le (edges k B) (mids k B)
      rw [edge_card (Nat.factorial_pos _)] at ha
      have hb := mid_card k B
      dsimp [K] at h
      omega
    obtain ⟨v,hv⟩ := large_local hp hc
    exact ⟨v,(fun z hz => hv z (mem_union_left _ hz)),
      (fun z hz hbad => hv z (mem_union_right _ hz) ((dvd_pow_self p (by decide : 2≠0)).trans hbad))⟩

theorem marked_local {H T : Finset ℕ} {D u q : ℕ}
    (hu : u  ≤  D) (hne : u ∉ H) (hH : ∀ h ∈ H, h ≤ D) (hT : ∀ z ∈ T, z ≤ D)
    (hq : 2*D+2  <  q) : LocalOK H T q (q-u) := by
  refine ⟨?_,?_⟩
  · intro h hh bad
    obtain ⟨v,hv⟩ := bad
    have huq : u ≤ q := by omega
    have hhD := hH h hh
    have hvone : v=1 := by
      by_cases h0 : v=0
      · simp [h0] at hv; omega
      by_contra hf
      have hv2 : 2 ≤ v := by omega
      have hmul := Nat.mul_le_mul_left q hv2
      omega
    simp [hvone] at hv
    exact hne (by rwa [show u=h by omega])
  · intro z hz hb
    have hd := hT z hz
    have hpos : 0 < q-u+z := by omega
    have hbound := Nat.le_of_dvd hpos hb
    have hsq : 2*q ≤ q^2 := by nlinarith [Nat.sub_add_cancel (show 2 ≤ q by omega : 2 ≤ q)]
    omega

noncomputable def markingPrime (D u : ℕ) := Nat.nth Nat.Prime (2*D+3+u)

theorem mark_large (D u : ℕ) : 2*D+2  <  markingPrime D u := by
  have H : 2*D+3+u  ≤  Nat.nth Nat.Prime (2*D+3+u) := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _
  unfold markingPrime
  omega

theorem mark_inj (D : ℕ) : Function.Injective (markingPrime D) := by
  intro u v huv
  have h := (Nat.nth_injective Nat.infinite_setOfPred_prime) huv
  omega

theorem power_pattern : OMA.R_oeis_a244266_R1.H2 := by
  classical
  intro k hk
  let B := (k+k*k+2).factorial
  let H := edges k B
  let T := mids k B
  let D := (H∪T).sup id
  have hH : ∀ h∈H,h ≤ D := fun h hh => Finset.le_sup (f:=id) (mem_union_left T hh)
  have hT : ∀ z∈T,z ≤ D := fun z hz => Finset.le_sup (f:=id) (mem_union_right H hz)
  let Bad (p : ℕ) := ∃ u : ℕ, u ≤ D ∧ u∉H ∧ markingPrime D u=p
  let f (p : ℕ) := if hp:p.Prime then (compatible (k:=k) p hp).choose else 0
  let v (p : ℕ) := if hp:Bad p then p-hp.choose else f p
  have vgood (p : ℕ) (hp : p.Prime) : LocalOK H T p (v p) := by
    by_cases h : Bad p
    · have hq := mark_large D h.choose
      rw [h.choose_spec.2.2] at hq
      simpa only [v,dif_pos h] using marked_local h.choose_spec.1 h.choose_spec.2.1 hH hT hq
    · simpa only [v,dif_neg h,f,dif_pos hp] using (compatible (k:=k) p hp).choose_spec
  refine ⟨H,T,D,markingPrime D D,v,?_,disjoint_shifts (Nat.factorial_pos _),vgood,?_,?_,?_⟩
  · change k ≤ (edges k B).card
    rw [edge_card (show 0 < B from Nat.factorial_pos _)]
  · intro h hh
    refine ⟨hH h hh,?_⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    exact ⟨B*2^i,by ring⟩
  · intro u hu hbad
    let q := markingPrime D u
    have hm : Bad q := ⟨u,hu,hbad,rfl⟩
    have hq := mark_large D u
    have huq : u ≤ q := by dsimp [q]; omega
    refine ⟨q,Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,
      Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.add_le_add_left hu _),?_⟩
    simp only [v,dif_pos hm,mark_inj D hm.choose_spec.2.2,Nat.sub_add_cancel huq,dvd_refl]
  · intro a ha b hb hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have hij : i≠j := fun he => hn (he ▸ rfl)
    exact ⟨2*B*(2^i+2^j),mid_mem (mem_range.mp hi) (mem_range.mp hj) hij,by ring,
      ⟨B*(2^i+2^j),by ring⟩⟩

theorem sun_of_cluster_sieve (hsieve : OMA.R_oeis_a244266_R1.H1) : OMA.S_oeis_a244266.Sun :=
  OMA.R_oeis_a244266_R1.main hsieve power_pattern

/-- If b>r, the mean of r powers of b can be a power of b only for a constant list. -/
theorem rigidity_of_means {r b j : ℕ} (hr : 0 < r) (hb : r < b) (e : Fin r → ℕ)
    (hs : ∑ i, b^(e i) = r*b^j) : ∀ i, e i=j := by
  have hb' : 1 < b := by omega
  have upper (i : Fin r) : e i ≤ j := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by omega : 0 < b) (show j+1 ≤ e i by omega)
    rw [pow_succ] at hh
    have he : b^(e i)  ≤  ∑ u, b^(e u) := Finset.single_le_sum (f:=fun u => b^(e u)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hlt : r*b^j  <  b*b^j := Nat.mul_lt_mul_of_pos_right hb (by positivity)
    rw [hs] at he
    rw [Nat.mul_comm (b^j) b] at hh
    omega
  intro i
  by_contra hne
  have hlt : e i < j := lt_of_le_of_ne (upper i) hne
  have hsum : ∑ u : Fin r, b^(e u)  <  ∑ _u : Fin r, b^j :=
    Finset.sum_lt_sum (fun u _ => Nat.pow_le_pow_right (by omega) (upper u))
      ⟨i,mem_univ _,Nat.pow_lt_pow_right hb' hlt⟩
  simp [hs] at hsum

end PairSquare
