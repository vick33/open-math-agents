import Mathlib
namespace OMA.PrimeClusterAttainment
open Finset
def connected (g : ℕ) (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x < y → ∃ z ∈ s, x < z ∧ z ≤ y ∧ z ≤ x+g
def admissible (s : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r < p, ∀ x ∈ s, x%p ≠ r

theorem crossing {g l b a : ℕ} {s : Finset ℕ} (hc : connected g s) (ha : a ∈ s)
    (hb : b ∈ s) (hal : a ≤ l) (hlb : l < b) :
    ∃ z ∈ s, l < z ∧ z ≤ b ∧ z ≤ l+g := by
  let left := s.filter (· ≤ l)
  have hl : left.Nonempty := ⟨a, mem_filter.mpr ⟨ha,hal⟩⟩
  let m := left.max' hl
  obtain ⟨hm,hml⟩ : m ∈ s ∧ m ≤ l := mem_filter.mp (left.max'_mem hl)
  obtain ⟨z,hz,hmz,hzb,hzg⟩ := hc m hm b hb (by omega)
  refine ⟨z,hz,?_,hzb,by omega⟩
  by_contra! h
  have := left.le_max' z (mem_filter.mpr ⟨hz,h⟩)
  omega

/-- A common bounded length contains a block of g omitted sites in every bounded-gap admissible pattern. -/
theorem uniform_card_bound (g : ℕ) :
    ∃ B, ∀ s : Finset ℕ, admissible s → connected g s → s.card ≤ B := by
  classical
  let P := (range (g+2)).filter Nat.Prime
  let L : ℕ := ∏ p ∈ P, p
  have hprime (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.mp hp).2
  have hn : ∀ p ∈ P, p ≠ 0 := fun p hp => (hprime p hp).ne_zero
  have hpos : 0 < L := Finset.prod_pos fun p hp => (hprime p hp).pos
  have hcop : Set.Pairwise (P : Set ℕ) (fun p q => Nat.Coprime p q) :=
    fun p hp q hq hne => (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hne
  refine ⟨2*L+g+3,?_⟩
  intro s had hc
  by_cases hem : s.Nonempty
  · let r := fun p : ℕ => if hp : p.Prime then (had p hp).choose else 0
    have hr (p : ℕ) (hp : p.Prime) : r p < p ∧ ∀ x ∈ s, x%p ≠ r p := by
      simpa [r,hp] using (had p hp).choose_spec
    let z := Nat.chineseRemainderOfFinset r id P hn hcop
    have hz : z.val < L := Nat.chineseRemainderOfFinset_lt_prod r id hn hcop
    let a := s.min' hem
    let b := s.max' hem
    let t := (a/L+1)*L+z.val
    have ha : a ≤ t := by
      have h := Nat.mod_add_div a L; have hm := Nat.mod_lt a hpos
      dsimp [t];rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a/L) L]; omega
    have hta : t ≤ a+2*L := by
      have h := Nat.mod_add_div a L
      dsimp [t];rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a/L) L]; omega
    have ban (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ g+1) : t+j ∉ s := by
      obtain ⟨p,hp,hpj⟩ := Nat.exists_prime_and_dvd (show j≠1 by omega)
      have hpg : p ≤ g+1 := (Nat.le_of_dvd (by omega : 0<j) hpj).trans hj'
      have hpm : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
      have hpl : p ∣ L := Finset.dvd_prod_of_mem id hpm
      have hm : (t+j)%p = r p := by
        dsimp [t]
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hpj, Nat.add_zero, Nat.mod_mod,
          Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hpl _),
          Nat.zero_add, Nat.mod_mod]
        have h : z.val % p = r p % p := z.property p hpm
        exact Eq.trans h (Nat.mod_eq_of_lt (hr p hp).1)
      exact fun hx => (hr p hp).2 _ hx hm
    have hb : b ≤ t+g+1 := by
      by_contra! high
      obtain ⟨x,hx,hxl,-,hxu⟩ := crossing hc (s.min'_mem hem) (s.max'_mem hem)
        (show a ≤ t+1 by omega) (show t+1 < b by omega)
      exact ban (x-t) (by omega) (by omega) (by simpa [Nat.add_sub_of_le (by omega : t≤x)] using hx)
    have sub : s ⊆ Icc a (a+2*L+g+1) := by
      intro x hx
      exact mem_Icc.mpr ⟨s.min'_le x hx, by have := s.le_max' x hx; omega⟩
    have hcard := card_le_card sub
    rw [Nat.card_Icc] at hcard
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hem]

theorem maximum_exists (g : ℕ) :
    ∃ s : Finset ℕ, s.Nonempty ∧ admissible s ∧ connected g s ∧
      ∀ t : Finset ℕ, admissible t → connected g t → t.card ≤ s.card := by
  classical
  obtain ⟨B,hB⟩ := uniform_card_bound g
  let sizes := (range (B+1)).filter (fun k => ∃ s : Finset ℕ, admissible s ∧ connected g s ∧ s.card=k)
  have had : admissible {0} := by
    intro p hp
    refine ⟨1,hp.one_lt,?_⟩
    simp
  have hc : connected g {0} := by simp [connected]
  have h1 : 1 ∈ sizes := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,{0},had,hc,by simp⟩
    have := hB {0} had hc
    simp only [card_singleton] at this
    omega
  let M := sizes.max' ⟨1,h1⟩
  obtain ⟨s,hs,cs,hcard⟩ := (mem_filter.mp (sizes.max'_mem ⟨1,h1⟩)).2
  have hpos : 1 ≤ M := sizes.le_max' 1 h1
  refine ⟨s,card_pos.mp (by omega),hs,cs,?_⟩
  intro t ht ct
  have htB := hB t ht ct
  exact hcard.symm ▸ sizes.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (by omega),t,ht,ct,rfl⟩)
theorem connected_subset (g k : ℕ) (s : Finset ℕ) (hc : connected g s) (hk : k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧ connected g t := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : k = s.card
    · exact ⟨s,subset_rfl,he.symm,hc⟩
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.max' hs
    have hm : m ∈ s := s.max'_mem hs
    have hconn : connected g (s.erase m) := by
      intro x hx y hy hxy
      obtain ⟨hyne,hys⟩ := mem_erase.mp hy
      obtain ⟨z,hz,hxz,hzy,hzg⟩ := hc x (mem_of_mem_erase hx) y hys hxy
      have hymax : y ≤ m := s.le_max' y hys
      exact ⟨z,mem_erase.mpr ⟨by omega,hz⟩,hxz,hzy,hzg⟩
    have hcard : k ≤ (s.erase m).card := by rw [card_erase_of_mem hm]; omega
    obtain ⟨t,ht,htk,htc⟩ := ih (s.erase m) (erase_ssubset hm) hconn hcard
    exact ⟨t,ht.trans (erase_subset _ _),htk,htc⟩

theorem large_primes_admissible {s : Finset ℕ} (hp : ∀ x ∈ s, Nat.Prime x)
    (hlo : ∀ x ∈ s, s.card < x) : admissible s := by
  intro p hprime
  by_cases h : p ≤ s.card
  · refine ⟨0,hprime.pos,?_⟩
    intro x hx hh
    have hdiv := Nat.dvd_of_mod_eq_zero hh
    have hne : p ≠ x := by have := hlo x hx; omega
    exact ((hp x hx).eq_one_or_self_of_dvd p hdiv).elim hprime.ne_one hne
  · by_contra! hh
    have sub : range p ⊆ s.image (· % p) := by
      intro r hr
      obtain ⟨x,hx,he⟩ := hh r (mem_range.mp hr)
      exact mem_image.mpr ⟨x,hx,he⟩
    have sz := (card_le_card sub).trans card_image_le
    simp at sz
    omega

theorem insert_near {g p q : ℕ} {s : Finset ℕ}
    (hc : connected g s) (hq : q ∈ s) (hpq : p ≤ q+g) (hqp : q ≤ p+g) :
    connected g (insert p s) := by
  intro x hx y hy hxy
  rcases mem_insert.mp hx with hxp|hxs
  · subst x
    rcases mem_insert.mp hy with hyp|hy
    · omega
    · by_cases hq' : q ≤ p
      · obtain ⟨z,hz,hpz,hzy,hzg⟩ := crossing hc hq hy hq' hxy
        exact ⟨z,mem_insert_of_mem hz,hpz,hzy,hzg⟩
      · by_cases hqy : q ≤ y
        · exact ⟨q,mem_insert_of_mem hq,by omega,hqy,hqp⟩
        · exact ⟨y,mem_insert_of_mem hy,hxy,le_rfl,by omega⟩
  · rcases mem_insert.mp hy with hyp|hy
    · subst y
      by_cases hpx : p ≤ x+g
      · exact ⟨p,mem_insert_self _ _,hxy,le_rfl,hpx⟩
      · obtain ⟨z,hz,hxz,-,hzg⟩ := hc x hxs q hq (by omega)
        exact ⟨z,mem_insert_of_mem hz,hxz,by omega,hzg⟩
    · obtain ⟨z,hz,hxz,hzy,hzg⟩ := hc x hxs y hy hxy
      exact ⟨z,mem_insert_of_mem hz,hxz,hzy,hzg⟩

theorem translate_conn {g : ℕ} {s : Finset ℕ} (hc : connected g s) (k : ℕ) :
    connected g (s.image (k+·)) := by
  intro x hx y hy hxy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨c,hc',hac,hcb,hcg⟩ := hc a ha b hb (by omega)
  exact ⟨k+c,mem_image.mpr ⟨c,hc',rfl⟩,by omega,by omega,by omega⟩

/-- Entire finite component of the graph of primes at distance at most g. -/
def primeCluster (g : ℕ) (s : Finset ℕ) : Prop :=
  s.Nonempty ∧ connected g s ∧ (∀ p ∈ s, Nat.Prime p) ∧
  ∀ p : ℕ, p.Prime → ∀ q ∈ s, p ≤ q+g → q ≤ p+g → p ∈ s

theorem cluster_iff_maximal {g : ℕ} {s : Finset ℕ} :
    primeCluster g s ↔ s.Nonempty ∧ connected g s ∧ (∀ p ∈ s, Nat.Prime p) ∧
      ∀ t : Finset ℕ, s ⊆ t → connected g t → (∀ p ∈ t, Nat.Prime p) → t = s := by
  classical
  constructor
  · rintro ⟨hne,hc,hprime,hclosed⟩
    refine ⟨hne,hc,hprime,?_⟩
    intro t hsub hct hpt
    apply Subset.antisymm _ hsub
    intro x hxt
    by_contra hxs
    obtain ⟨q,hq⟩ := hne
    by_cases hqx : q < x
    · let A := s.filter (· < x)
      have ha : A.Nonempty := ⟨q,mem_filter.mpr ⟨hq,hqx⟩⟩
      let z := A.max' ha
      obtain ⟨hz,hzx⟩ : z ∈ s ∧ z < x := mem_filter.mp (A.max'_mem ha)
      obtain ⟨y,hy,hzy,hyx,hyg⟩ := hct z (hsub hz) x hxt hzx
      have hys := hclosed y (hpt y hy) z hz hyg (by omega)
      have hyx' : y < x := lt_of_le_of_ne hyx (by rintro rfl; exact hxs hys)
      have := A.le_max' y (mem_filter.mpr ⟨hys,hyx'⟩)
      omega
    · let A := t.filter (fun y => y ≤ q ∧ y ∉ s)
      have ha : A.Nonempty := ⟨x,mem_filter.mpr ⟨hxt,by omega,hxs⟩⟩
      let z := A.max' ha
      obtain ⟨hz,hzq,hzs⟩ : z ∈ t ∧ z ≤ q ∧ z ∉ s := mem_filter.mp (A.max'_mem ha)
      have hzq' : z < q := lt_of_le_of_ne hzq (fun he => hzs (he ▸ hq))
      obtain ⟨y,hy,hzy,hyq,hyg⟩ := hct z hz q (hsub hq) hzq'
      have hys : y ∈ s := by
        by_contra hn
        have := A.le_max' y (mem_filter.mpr ⟨hy,hyq,hn⟩)
        omega
      exact hzs (hclosed z (hpt z hz) y hys (by omega) hyg)
  · rintro ⟨hne,hc,hprime,hm⟩
    refine ⟨hne,hc,hprime,?_⟩
    intro p hp q hq hpq hqp
    have eq := hm (insert p s) (subset_insert _ _) (insert_near hc hq hpq hqp)
      (by intro x hx; rcases mem_insert.mp hx with he|hs; simpa [he] using hp; exact hprime x hs)
    rw [← eq]
    exact mem_insert_self _ _

/-- Qualitative Dickson/Hardy–Littlewood prime tuples for translates of a finite offset set. -/
def primeTuples : Prop :=
  ∀ s : Finset ℕ, admissible s → ∀ n : ℕ, ∃ k > n, ∀ h ∈ s, Nat.Prime (k+h)

/-- A certificate that a shape cannot be enlarged by one site after any
translation suffices for exact prime-cluster occurrences. -/
theorem saturated_shape_realized (g : ℕ) (s : Finset ℕ) (hne : s.Nonempty)
    (hc : connected g s)
    (sat : ∀ k p : ℕ, p ∉ s.image (k+·) → connected g (insert p (s.image (k+·))) →
      ¬admissible (insert p (s.image (k+·))))
    (inf : ∀ n : ℕ, ∃ k > n, ∀ h ∈ s, Nat.Prime (k+h)) (n : ℕ) :
    ∃ k > n, primeCluster g (s.image (k+·)) := by
  obtain ⟨k,hk,hprime⟩ := inf (n+s.card+g+1)
  let t := s.image (k+·)
  have ht : t.card = s.card := card_image_of_injective _ (fun a b he => by omega)
  have htconn : connected g t := translate_conn hc k
  have far (p : ℕ) (hp : p ∈ t) : k ≤ p := by
    obtain ⟨a,-,rfl⟩ := mem_image.mp hp;omega
  have allp (p : ℕ) (hp : p ∈ t) : p.Prime := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact hprime a ha
  refine ⟨k,by omega,hne.image _,htconn,allp,?_⟩
  intro p hp q hq hpq hqp
  by_contra hn
  apply sat k p hn (insert_near htconn hq hpq hqp)
  have hcard : (insert p t).card = s.card+1 := by rw [card_insert_of_notMem hn,ht]
  exact large_primes_admissible
    (by intro x hx; rcases mem_insert.mp hx with rfl|hy; exact hp; exact allp x hy)
    (by intro x hx; rw [hcard]; rcases mem_insert.mp hx with rfl|hy
        · have := far q hq; omega
        · have := far x hy; omega)

/-- Every largest admissible shape, in its given orientation, occurs as an entire
prime cluster whenever all its translates are simultaneously prime arbitrarily far out. -/
theorem maximal_shape_realized (g : ℕ) (s : Finset ℕ) (hs : s.Nonempty)
    (hc : connected g s)
    (largest : ∀ t : Finset ℕ, admissible t → connected g t → t.card ≤ s.card)
    (inf : ∀ n : ℕ, ∃ k > n, ∀ h ∈ s, Nat.Prime (k+h)) (n : ℕ) :
    ∃ k > n, primeCluster g (s.image (k+·)) := by
  apply saturated_shape_realized g s hs hc _ inf n
  intro k p hout hcon had
  have hcard : (s.image (k+·)).card = s.card :=
    card_image_of_injective _ (fun a b he => by omega)
  have h := largest _ had hcon
  rw [card_insert_of_notMem hout,hcard] at h
  omega

/-- The prime-tuples conjecture implies unbounded occurrence of entire prime clusters
attaining the true finite maximum for every allowed gap, hence in particular for 2n. -/
theorem hardy_littlewood_cluster_attainment (HL : primeTuples) (g : ℕ) :
    ∃ M : ℕ, (∃ h : Finset ℕ, admissible h ∧ connected g h ∧ h.card=M) ∧
      (∀ h : Finset ℕ, admissible h → connected g h → h.card ≤ M) ∧
      ∀ n : ℕ, ∃ s : Finset ℕ, primeCluster g s ∧ s.card=M ∧ ∀ x ∈ s, n<x := by
  obtain ⟨h,hh,had,hc,hm⟩ := maximum_exists g
  refine ⟨h.card,⟨h,had,hc,rfl⟩,hm,?_⟩
  intro n
  obtain ⟨k,hk,hc'⟩ := maximal_shape_realized g h hh hc hm (HL h had) n
  refine ⟨h.image (k+·),hc',card_image_of_injective _ (fun a b he => by omega),?_⟩
  intro x hx
  obtain ⟨i,-,rfl⟩ := mem_image.mp hx
  omega

theorem realization_iff {g : ℕ} {h : Finset ℕ} (hne : h.Nonempty) (hc : connected g h)
    (largest : ∀ t : Finset ℕ, admissible t → connected g t → t.card ≤ h.card) :
    (∀ n : ℕ, ∃ k > n, primeCluster g (h.image (k+·))) ↔
      (∀ n : ℕ, ∃ k > n, ∀ x ∈ h, Nat.Prime (k+x)) := by
  constructor
  · intro hs n
    obtain ⟨k,hk,hcluster⟩ := hs n
    exact ⟨k,hk,fun x hx => hcluster.2.2.1 _ (mem_image.mpr ⟨x,hx,rfl⟩)⟩
  · exact maximal_shape_realized g h hne hc largest

theorem eventual_prime_upper (g M : ℕ)
    (largest : ∀ t : Finset ℕ, admissible t → connected g t → t.card ≤ M)
    (s : Finset ℕ) (hc : connected g s) (hp : ∀ x ∈ s, x.Prime)
    (hfar : ∀ x ∈ s, M+1<x) : s.card ≤ M := by
  by_contra! h
  obtain ⟨t,ht,htc,htcon⟩ := connected_subset g (M+1) s hc (by omega)
  have := largest t (large_primes_admissible (fun x hx => hp x (ht hx))
    (fun x hx => htc ▸ hfar x (ht hx))) htcon
  omega

end OMA.PrimeClusterAttainment
#print axioms OMA.PrimeClusterAttainment.uniform_card_bound
#print axioms OMA.PrimeClusterAttainment.maximum_exists
#print axioms OMA.PrimeClusterAttainment.cluster_iff_maximal
#print axioms OMA.PrimeClusterAttainment.saturated_shape_realized
#print axioms OMA.PrimeClusterAttainment.maximal_shape_realized
#print axioms OMA.PrimeClusterAttainment.hardy_littlewood_cluster_attainment
#print axioms OMA.PrimeClusterAttainment.realization_iff
#print axioms OMA.PrimeClusterAttainment.eventual_prime_upper
namespace OMA.PrimeClusterAttainment
open Finset
private theorem missing_when_card_lt (s : Finset ℕ) {p : ℕ} (h : s.card < p) :
    ∃ r < p, ∀ x ∈ s, x%p ≠ r := by
  by_contra! hh
  have sub : range p ⊆ s.image (· % p) := by
    intro r hr
    obtain ⟨x,hx,he⟩ := hh r (mem_range.mp hr)
    exact mem_image.mpr ⟨x,hx,he⟩
  have sz := (card_le_card sub).trans card_image_le
  simp at sz
  omega

/-- Add prime offsets that force a single specified different translate to be composite.
All auxiliary sites can be put above an arbitrary bound. -/
theorem forbid_one (s : Finset ℕ) (h0 : ℕ) (hmem : h0 ∈ s) (had : admissible s)
    (x B : ℕ) (hx : x ∉ s) : ∃ (u : Finset ℕ) (L : ℕ), s ⊆ u ∧ admissible u ∧
      (∀ z ∈ u, z ∈ s ∨ B<z) ∧
      ∀ k > L, (∀ i ∈ u, Nat.Prime (k+i)) → ¬Nat.Prime (k+x) := by
  classical
  obtain ⟨l,hlbig,hl⟩ := Nat.exists_infinite_primes (max x (s.sup id) + 1)
  have hxl : x < l := by have := le_max_left x (s.sup id); omega
  have hslt (z : ℕ) (hz : z ∈ s) : z < l := by
    have hh : z ≤ s.sup id := Finset.le_sup (f:=id) hz
    have := le_max_right x (s.sup id)
    omega
  let P := (range (s.card+l+1)).filter Nat.Prime
  let prod : ℕ := ∏ p ∈ P, p
  have hpm (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.mp hp).2
  have hn : ∀ p ∈ P, p ≠ 0 := fun p hp => (hpm p hp).ne_zero
  have hc : Set.Pairwise (P : Set ℕ) (fun p q => Nat.Coprime p q) :=
    fun p hp q hq hne => (Nat.coprime_primes (hpm p hp) (hpm q hq)).mpr hne
  have hp0 : 0 < prod := Finset.prod_pos fun p hp => (hpm p hp).pos
  have hlP : l ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),hl⟩
  let coeff (j p : ℕ) := if p=l then j else h0
  let z (j : ℕ) := Nat.chineseRemainderOfFinset (coeff j) id P hn hc
  let d (j : ℕ) := (z j).val + (B+1)*prod
  have d_big (j : ℕ) : B<d j := by
    dsimp [d]
    nlinarith [Nat.mul_le_mul_left (B+1) (show 1 ≤ prod by omega)]
  have dmod (j p : ℕ) (hp : p ∈ P) : d j % p = coeff j p % p := by
    have hdiv : p ∣ prod := Finset.dvd_prod_of_mem id hp
    have hh : (z j).val%p = coeff j p%p := (z j).property p hp
    simpa [d, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdiv (B+1))] using hh
  let J := (range l).erase x
  let u := s ∪ J.image d
  have hsu : s ⊆ u := subset_union_left
  have hul : u.card ≤ s.card+l := by
    have hj : J.card ≤ l := (Finset.card_erase_le).trans (by simp)
    exact (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans hj) _)
  refine ⟨u,l,hsu,?_,?_,?_⟩
  · intro p hp
    by_cases small : p ≤ s.card+l
    · have hP : p∈P := mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
      by_cases eql : p=l
      · subst p
        refine ⟨x,hxl,?_⟩
        intro b hb
        rcases mem_union.mp hb with hs|hd
        · rw [Nat.mod_eq_of_lt (hslt b hs)]
          exact fun be => hx (be ▸ hs)
        · obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
          obtain ⟨jneq,jr⟩ := mem_erase.mp hj
          rw [dmod j l hlP]
          simpa [coeff, Nat.mod_eq_of_lt (mem_range.mp jr)] using jneq
      · obtain ⟨r,hr,havoid⟩ := had p hp
        refine ⟨r,hr,?_⟩
        intro b hb
        rcases mem_union.mp hb with hs|hd
        · exact havoid b hs
        · obtain ⟨j,-,rfl⟩ := mem_image.mp hd
          simpa [dmod j p hP,coeff,eql] using havoid h0 hmem
    · exact missing_when_card_lt u (by omega)
  · intro b hb
    rcases mem_union.mp hb with hs|hd
    · exact Or.inl hs
    · obtain ⟨j,-,rfl⟩ := mem_image.mp hd
      exact Or.inr (d_big j)
  · intro k hk primes
    let j := (l-(k%l))%l
    have hj : j<l := Nat.mod_lt _ hl.pos
    have hkm := Nat.mod_lt k hl.pos
    have annih : (k + (l-k%l))%l = 0 := by
      rw [Nat.add_mod, Nat.add_mod_mod]
      rw [Nat.add_sub_of_le (by omega : k%l ≤ l),Nat.mod_self]
    have prime_conflict (m : ℕ) (hzero : (k+m)%l=0) (p : Nat.Prime (k+m)) : False := by
      have hh := p.eq_one_or_self_of_dvd l (Nat.dvd_of_mod_eq_zero hzero)
      rcases hh with hh|hh
      · exact hl.ne_one hh
      · omega
    by_cases he : j=x
    · apply prime_conflict x
      rw [← he]
      simpa [j, Nat.add_mod_mod] using annih
    · have hjJ : j ∈ J := mem_erase.mpr ⟨he,mem_range.mpr hj⟩
      have hp := primes (d j) (mem_union_right s (mem_image.mpr ⟨j,hjJ,rfl⟩))
      have heq : d j % l = j := by simpa [coeff,Nat.mod_eq_of_lt hj] using dmod j l hlP
      exfalso
      apply prime_conflict (d j) _ hp
      rw [Nat.add_mod,heq]
      have h := annih
      simpa [j,Nat.add_mod] using h

end OMA.PrimeClusterAttainment

namespace OMA.PrimeClusterAttainment
open Finset

/-- Admissible prime tuples alone allow any finite disjoint list of composite prescriptions. -/
private theorem mixed_nonempty (HL : primeTuples) (s t : Finset ℕ) (had : admissible s)
    (disj : ∀ x ∈ t, x ∉ s) (N : ℕ) (hn : s.Nonempty) :
    ∃ k > N, (∀ x ∈ s, Nat.Prime (k+x)) ∧ ∀ x ∈ t, ¬ Nat.Prime (k+x) := by
  classical
  induction t using Finset.induction_on generalizing s N with
  | empty =>
    obtain ⟨k,hk,h⟩ := HL s had N
    exact ⟨k,hk,h,by simp⟩
  | @insert x t hx ih =>
    obtain ⟨a,ha⟩ := hn
    obtain ⟨u,L,hsu,hu,hyde,hno⟩ := forbid_one s a ha had x (t.sup id) (disj x (mem_insert_self _ _))
    have hd : ∀ y ∈ t, y ∉ u := by
      intro y hy hyn
      rcases hyde y hyn with hy0|hy0
      · exact disj y (mem_insert_of_mem hy) hy0
      · exact (not_lt_of_ge (Finset.le_sup (f:=id) hy)) hy0
    obtain ⟨k,hk,hpr,hco⟩ := ih u hu hd (max L N) ⟨a,hsu ha⟩
    have hL : L < k := lt_of_le_of_lt (le_max_left _ _) hk
    refine ⟨k,lt_of_le_of_lt (le_max_right _ _) hk,fun z hz => hpr _ (hsu hz),?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|ht
    · exact hno k hL hpr
    · exact hco _ ht

theorem mixed_patterns (HL : primeTuples) (s t : Finset ℕ) (had : admissible s)
    (disj : ∀ x ∈ t, x ∉ s) (N : ℕ) :
    ∃ k > N, (∀ x ∈ s, Nat.Prime (k+x)) ∧ ∀ x ∈ t, ¬ Nat.Prime (k+x) := by
  classical
  by_cases hn : s.Nonempty
  · exact mixed_nonempty HL s t had disj N hn
  · have hs : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst s
    let a := t.sup id + 1
    have hu : admissible {a} := by
      intro p hp
      apply missing_when_card_lt
      simpa using hp.one_lt
    have h' : ∀ z ∈ t, z ∉ ({a} : Finset ℕ) := by
      intro z hz
      have hle : z ≤ t.sup id := Finset.le_sup (f:=id) hz
      simp only [mem_singleton]; dsimp [a]; omega
    obtain ⟨k,hk,-,hc⟩ := mixed_nonempty HL {a} t hu h' N ⟨a,by simp⟩
    exact ⟨k,hk,by simp,hc⟩

#print axioms forbid_one
#print axioms mixed_patterns
end OMA.PrimeClusterAttainment

namespace OMA.PrimeClusterAttainment
open Finset

theorem admissible_shift (s : Finset ℕ) (hs : admissible s) (a : ℕ) :
    admissible (s.image (a+·)) := by
  intro p hp
  obtain ⟨r,hr,havoid⟩ := hs p hp
  refine ⟨(a+r)%p,Nat.mod_lt _ hp.pos,?_⟩
  intro z hz h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  have he : a+v ≡ a+r [MOD p] := h
  have hh : v ≡ r [MOD p] := Nat.ModEq.add_left_cancel' a he
  exact havoid v hv (by simpa [Nat.ModEq,Nat.mod_eq_of_lt hr] using hh)

/-- Under the ordinary qualitative prime-tuples conjecture every connected admissible
pattern, including a non-saturated pattern, occurs as an entire prime cluster arbitrarily far out. -/
theorem every_shape_realized (HL : primeTuples) (g : ℕ) (s : Finset ℕ) (hn : s.Nonempty)
    (hc : connected g s) (had : admissible s) (N : ℕ) :
    ∃ b > N, primeCluster g (s.image (b+·)) := by
  classical
  let u := s.image (g+·)
  let t := range (g+s.sup id+g+1) \ u
  have hu : admissible u := admissible_shift s had g
  have hdis : ∀ z ∈ t, z ∉ u := fun z hz => (mem_sdiff.mp hz).2
  obtain ⟨k,hk,hpr,hco⟩ := mixed_patterns HL u t hu hdis N
  refine ⟨k+g,by omega,hn.image _,translate_conn hc _,?_,?_⟩
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    have := hpr (g+z) (mem_image.mpr ⟨z,hz,rfl⟩)
    simpa [Nat.add_assoc] using this
  · intro p pp q hq h1 h2
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
    have hp : k ≤ p := by omega
    have hz' : z ≤ s.sup id := Finset.le_sup (f:=id) hz
    have hlim : p-k < g+s.sup id+g+1 := by omega
    have inside : p-k ∈ u := by
      by_contra he
      have hh := hco (p-k) (mem_sdiff.mpr ⟨mem_range.mpr hlim,he⟩)
      exact hh (by simpa [Nat.add_sub_of_le hp] using pp)
    obtain ⟨v,hv,heq⟩ := mem_image.mp inside
    exact mem_image.mpr ⟨v,hv,by omega⟩

#print axioms every_shape_realized
end OMA.PrimeClusterAttainment

namespace OMA.PrimeClusterAttainment
open Finset

/-- A single required prime with any finite collection of different required composites
is unconditional by Dirichlet's theorem in a reduced arithmetic progression. -/
theorem singleton_pattern (x : ℕ) (t : Finset ℕ) (hx : x ∉ t) (N : ℕ) :
    ∃ k > N, Nat.Prime (k+x) ∧ ∀ i ∈ t, ¬ Nat.Prime (k+i) := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (x+t.sup id+3)
  let d (i : ℕ) := p-x+i
  let M := ∏ i ∈ t, d i
  have large (i : ℕ) : 1 < d i := by dsimp [d]; omega
  have cop : p.Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    apply prime.coprime_iff_not_dvd.mpr
    intro hd
    have hu : i ≤ t.sup id := Finset.le_sup (f:=id) hi
    have hne : i ≠ x := fun he => hx (he ▸ hi)
    have hdpos : 0 < d i := by have := large i; omega
    have h2 : d i < 2*p := by dsimp [d]; omega
    have hle : p ≤ d i := Nat.le_of_dvd hdpos hd
    obtain ⟨v,hv⟩ := hd
    have hv1 : v ≤ 1 := by by_contra! h; nlinarith
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv1 with hv'|hv' <;>
      rw [hv'] at hv <;> simp at hv <;> dsimp [d] at hv <;> omega
  have hM : 0 < M := prod_pos fun i _ => lt_trans (by decide : 0<1) (large i)
  obtain ⟨q,hq,pq,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (p+N) hM.ne' cop
  have hdiv : M ∣ q-p := (Nat.modEq_iff_dvd' (by omega)).mp hm.symm
  let k := q-p+(p-x)
  have he : k+x=q := by dsimp [k]; omega
  refine ⟨k,by dsimp [k]; omega,he ▸ pq,?_⟩
  intro i hi hp'
  have di : d i ∣ M := dvd_prod_of_mem _ hi
  have heq : k+i=(q-p)+d i := by dsimp [k,d]; omega
  have h : d i ∣ k+i := heq ▸ Nat.dvd_add (di.trans hdiv) (dvd_refl _)
  have hh := hp'.eq_one_or_self_of_dvd _ h
  have := large i
  rcases hh with hh|hh <;> omega

/-- Arbitrarily large isolated primes exist at every prescribed finite isolation radius. -/
theorem isolated_primes (g N : ℕ) : ∃ q > N, primeCluster g {q} := by
  classical
  let T := (range (2*g+1)).erase g
  obtain ⟨k,hk,hpr,hco⟩ := singleton_pattern g T (by simp [T]) N
  refine ⟨k+g,by omega,⟨k+g,by simp⟩,?_,by simpa using hpr,?_⟩
  · intro x hx y hy hlt
    simp only [mem_singleton] at hx hy; omega
  · intro p hp z hz h1 h2
    have hz' := mem_singleton.mp hz
    have hkp : k ≤ p := by omega
    by_contra h
    have hn : p-k ≠ g := by simp only [mem_singleton] at h; omega
    have hin : p-k ∈ T := mem_erase.mpr ⟨hn,mem_range.mpr (by omega)⟩
    exact hco _ hin (by simpa [Nat.add_sub_of_le hkp] using hp)

#print axioms singleton_pattern
#print axioms isolated_primes
end OMA.PrimeClusterAttainment
