import OMAReductions.R_oeis_a395970_R1

/-!
# Forty terms of the unrestricted lexicographic sequence A395970

A 121-label seed gives an infinite admissible completion of the forty values.
Through the first twenty positions, smaller candidates fail degree, primality
or covering inequalities. At that point every prime below 17 is saturated.
Every smaller positive composite candidate must therefore be a product of two
primes at least 17, since 17 cubed exceeds 2407. There are 1,279 such ordered
pairs across positions 20 through 39. In addition to single-row covers, a
two-row inequality bounds the sum of two residual degrees by comparing the
intersection and the union of their covering neighbourhoods.
-/

namespace A395970Forty
open OMA.S_oeis_a395970 OMA.R_oeis_a395970_R1


/-- The set whose cardinal is prescribed at index `n`. -/
def Nei (f : ℕ → ℕ) (n : ℕ) : Set ℕ := {m | m ≠ n ∧ 1 < (f m).gcd (f n)}


/-- The first child of vertex i in the tail forest. -/
def start (c : ℕ → ℕ) (R i : ℕ) := R + ∑ j ∈ Finset.range i, c j

@[simp] theorem start_zero (c : ℕ → ℕ) (R : ℕ) : start c R 0 = R := by simp [start]
@[simp] theorem start_succ (c : ℕ → ℕ) (R i : ℕ) : start c R (i+1) = start c R i + c i := by
  simp [start,Finset.sum_range_succ,Nat.add_assoc]

theorem start_mono (c : ℕ → ℕ) (R : ℕ) : Monotone (start c R) :=
  monotone_nat_of_le_succ (fun i => by simp)

def children (c : ℕ → ℕ) (R i : ℕ) : Finset ℕ :=
  Finset.Ico (start c R i) (start c R (i+1))

@[simp] theorem card_children (c : ℕ → ℕ) (R i : ℕ) : (children c R i).card = c i := by
  simp [children]

theorem child_above {c : ℕ → ℕ} {R i j : ℕ} (hgt : ∀ k, k < start c R k)
    (hj : j ∈ children c R i) : i < j ∧ R ≤ j := by
  have h := (Finset.mem_Ico.mp hj).1
  exact ⟨(hgt i).trans_le h,(by simp [start] : R ≤ start c R i).trans h⟩

theorem child_unique {c : ℕ → ℕ} {R i k j : ℕ} (hi : j ∈ children c R i)
    (hk : j ∈ children c R k) : i = k := by
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
  obtain ⟨h3,h4⟩ := Finset.mem_Ico.mp hk
  by_contra! hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact (Nat.not_lt_of_ge ((start_mono c R (Nat.succ_le_of_lt h)).trans h3)) h2
  · exact (Nat.not_lt_of_ge ((start_mono c R (Nat.succ_le_of_lt h)).trans h1)) h4

theorem exists_parent {c : ℕ → ℕ} {R j : ℕ} (hgt : ∀ k, k < start c R k)
    (hR : R ≤ j) : ∃ i, j ∈ children c R i := by
  have he : ∃ i, j < start c R (i+1) := ⟨j,Nat.lt_trans (Nat.lt_succ_self j) (hgt (j+1))⟩
  let i := Nat.find he
  refine ⟨i,Finset.mem_Ico.mpr ⟨?_,Nat.find_spec he⟩⟩
  cases h : i with
  | zero => simpa [h] using hR
  | succ k =>
    have hki : k < Nat.find he := by change k < i; omega
    exact Nat.le_of_not_gt (Nat.find_min he hki)

/-- A fresh prime is associated to each child index and carried exactly by that child and its parent. -/
def labels (c : ℕ → ℕ) (R i : ℕ) : Finset ℕ :=
  if R ≤ i then insert i (children c R i) else children c R i

theorem mem_labels {c : ℕ → ℕ} {R i t : ℕ} :
    t ∈ labels c R i ↔ (R ≤ i ∧ t = i) ∨ t ∈ children c R i := by
  by_cases h : R ≤ i <;> simp [labels,h]

theorem common_label {c : ℕ → ℕ} {R i j : ℕ} (hgt : ∀ k, k < start c R k)
    (hij : i ≠ j) :
    (∃ t ∈ labels c R i, t ∈ labels c R j) ↔
      i ∈ children c R j ∨ j ∈ children c R i := by
  constructor
  · rintro ⟨t,hi,hj⟩
    rcases mem_labels.mp hi with ⟨_,rfl⟩ | hi <;>
      rcases mem_labels.mp hj with ⟨_,h⟩ | hj
    · exact (hij h).elim
    · exact Or.inl hj
    · exact Or.inr (h ▸ hi)
    · exact (hij (child_unique hi hj)).elim
  · rintro (hi|hj)
    · exact ⟨i,mem_labels.mpr (.inl ⟨(child_above hgt hi).2,rfl⟩),mem_labels.mpr (.inr hi)⟩
    · exact ⟨j,mem_labels.mpr (.inr hj),mem_labels.mpr (.inl ⟨(child_above hgt hj).2,rfl⟩)⟩


/-- Multiplying by squared fresh edge-primes maintains positivity and compositeness. -/
def decorate (b κ : ℕ → ℕ) (L : ℕ → Finset ℕ) (i : ℕ) : ℕ :=
  b i * (∏ t ∈ L i, κ t)^2

theorem decorate_pos {b κ : ℕ → ℕ} {L : ℕ → Finset ℕ}
    (hb : ∀ i, 0 < b i) (hκ : ∀ t, (κ t).Prime) (i : ℕ) : 0 < decorate b κ L i := by
  exact Nat.mul_pos (hb i) (pow_pos (Finset.prod_pos fun t _ => (hκ t).pos) _)

theorem decorate_not_prime {b κ : ℕ → ℕ} {L : ℕ → Finset ℕ}
    (hb : ∀ i, ¬ (b i).Prime) (i : ℕ) : ¬ (decorate b κ L i).Prime := by
  intro h
  rcases Nat.prime_mul_iff.mp h with ⟨h,_⟩ | ⟨h,_⟩
  · exact hb i h
  · rw [pow_two,Nat.prime_mul_iff] at h
    rcases h with ⟨hp,he⟩ | ⟨hp,he⟩ <;> exact hp.ne_one he

theorem dvd_decorate {b κ : ℕ → ℕ} {L : ℕ → Finset ℕ} {r : ℕ} (hr : r.Prime)
    (hκ : ∀ t, (κ t).Prime) {i : ℕ} :
    r ∣ decorate b κ L i ↔ r ∣ b i ∨ ∃ t ∈ L i, r = κ t := by
  rw [decorate,hr.dvd_mul]
  constructor
  · rintro (hb|hw)
    · exact .inl hb
    · have hprod := hr.dvd_of_dvd_pow hw
      obtain ⟨t,ht,hd⟩ := (hr.prime.dvd_finsetProd_iff κ).mp hprod
      exact .inr ⟨t,ht,(Nat.prime_dvd_prime_iff_eq hr (hκ t)).mp hd⟩
  · rintro (hb|⟨t,ht,rfl⟩)
    · exact .inl hb
    · exact .inr ((Finset.dvd_prod_of_mem _ ht).trans (dvd_pow_self _ (by decide : 2 ≠ 0)))

theorem gcd_gt_iff {u v : ℕ} (hu : 0 < u) : 1 < u.gcd v ↔ ∃ r, r.Prime ∧ r ∣ u ∧ r ∣ v := by
  rw [← Nat.Prime.not_coprime_iff_dvd]
  change 1 < u.gcd v ↔ u.gcd v ≠ 1
  have := Nat.gcd_pos_of_pos_left v hu
  omega

theorem decorate_shared {b κ : ℕ → ℕ} {L : ℕ → Finset ℕ} (hb : ∀ i, 0 < b i)
    (hκ : ∀ t, (κ t).Prime) (hinj : Function.Injective κ) (hfresh : ∀ t i, ¬ κ t ∣ b i) (i j : ℕ) :
    1 < (decorate b κ L i).gcd (decorate b κ L j) ↔
      1 < (b i).gcd (b j) ∨ ∃ t ∈ L i, t ∈ L j := by
  rw [gcd_gt_iff (decorate_pos hb hκ _),gcd_gt_iff (hb i)]
  constructor
  · rintro ⟨r,hr,hi,hj⟩
    rcases (dvd_decorate hr hκ).mp hi with hi | ⟨t,ht,rfl⟩
    · rcases (dvd_decorate hr hκ).mp hj with hj | ⟨s,hs,rfl⟩
      · exact .inl ⟨r,hr,hi,hj⟩
      · exact (hfresh s i hi).elim
    · rcases (dvd_decorate hr hκ).mp hj with hj | ⟨s,hs,eq⟩
      · exact (hfresh t j hj).elim
      · exact .inr ⟨t,ht,hinj eq ▸ hs⟩
  · rintro (⟨r,hr,hi,hj⟩ | ⟨t,hi,hj⟩)
    · exact ⟨r,hr,(dvd_decorate hr hκ).mpr (.inl hi),(dvd_decorate hr hκ).mpr (.inl hj)⟩
    · exact ⟨κ t,hκ t,(dvd_decorate (hκ t) hκ).mpr (.inr ⟨t,hi,rfl⟩),
        (dvd_decorate (hκ t) hκ).mpr (.inr ⟨t,hj,rfl⟩)⟩

def older (b : ℕ → ℕ) (R i : ℕ) : Finset ℕ :=
  (Finset.range R).filter (fun j => j ≠ i ∧ 1 < (b j).gcd (b i))

def parents (c : ℕ → ℕ) (R i : ℕ) : Finset ℕ :=
  (Finset.range i).filter (fun j => i ∈ children c R j)

theorem mem_parents {c : ℕ → ℕ} {R i j : ℕ} (hgt : ∀ k, k < start c R k) :
    j ∈ parents c R i ↔ i ∈ children c R j := by
  simp only [parents,Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨(child_above hgt h).1,h⟩⟩

theorem card_parents {c : ℕ → ℕ} {R : ℕ} (hgt : ∀ k, k < start c R k) (i : ℕ) :
    (parents c R i).card = if R ≤ i then 1 else 0 := by
  split_ifs with h
  · obtain ⟨j,hj⟩ := exists_parent hgt h
    have he : parents c R i = {j} := by
      ext k
      simp only [mem_parents hgt,Finset.mem_singleton]
      exact ⟨fun hk => child_unique hk hj,fun e => e ▸ hj⟩
    simp [he]
  · have he : parents c R i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun _ hk => h (child_above hgt ((mem_parents hgt).mp hk)).2
    simp [he]

theorem old_shared_below {b : ℕ → ℕ} {R i j : ℕ} (hbR : ∀ k ≥ R, b k = 1)
    (hi : 1 < (b j).gcd (b i)) : j < R ∧ i < R := by
  constructor
  · by_contra! h
    simp [hbR _ h] at hi
  · by_contra! h
    simp [hbR _ h] at hi

theorem decorate_nei {b κ c : ℕ → ℕ} {R : ℕ} (hb : ∀ i, 0 < b i)
    (hbR : ∀ i ≥ R, b i = 1) (hκ : ∀ t, (κ t).Prime) (hinj : Function.Injective κ)
    (hfresh : ∀ t i, ¬ κ t ∣ b i) (hgt : ∀ k, k < start c R k) (i : ℕ) :
    Nei (decorate b κ (labels c R)) i =
      ↑(older b R i ∪ children c R i ∪ parents c R i) := by
  ext j
  simp only [Nei,Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_union,older,Finset.mem_filter,
    Finset.mem_range,mem_parents hgt,decorate_shared hb hκ hinj hfresh]
  constructor
  · rintro ⟨h,ho|hl⟩
    · exact .inl (.inl ⟨(old_shared_below hbR ho).1,h,ho⟩)
    · rcases (common_label hgt h).mp hl with hc | hp
      · exact .inl (.inr hc)
      · exact .inr hp
  · rintro ((⟨_,h,ho⟩|hc)|hp)
    · exact ⟨h,.inl ho⟩
    · have h := (child_above hgt hc).1.ne'
      exact ⟨h,.inr ((common_label hgt h).mpr (.inl hc))⟩
    · have h := (child_above hgt hp).1.ne
      exact ⟨h,.inr ((common_label hgt h).mpr (.inr hp))⟩

theorem decorate_degree {b κ c : ℕ → ℕ} {R : ℕ} (hb : ∀ i, 0 < b i)
    (hbR : ∀ i ≥ R, b i = 1) (hκ : ∀ t, (κ t).Prime) (hinj : Function.Injective κ)
    (hfresh : ∀ t i, ¬ κ t ∣ b i) (hgt : ∀ k, k < start c R k) (i : ℕ) :
    (Nei (decorate b κ (labels c R)) i).encard =
      ↑((older b R i).card + c i + (if R ≤ i then 1 else 0)) := by
  have hd1 : Disjoint (older b R i) (children c R i) := by
    refine Finset.disjoint_left.mpr fun j ho hc => ?_
    have hj := Finset.mem_range.mp (Finset.mem_filter.mp ho).1
    exact (Nat.not_lt_of_ge (child_above hgt hc).2) hj
  have hd2 : Disjoint (older b R i ∪ children c R i) (parents c R i) := by
    refine Finset.disjoint_left.mpr fun j ho hp => ?_
    have hc := (mem_parents hgt).mp hp
    rcases Finset.mem_union.mp ho with ho | ho
    · have hs := (Finset.mem_filter.mp ho).2.2
      exact (Nat.not_lt_of_ge (child_above hgt hc).2) (old_shared_below hbR hs).2
    · exact Nat.lt_asymm (child_above hgt hc).1 (child_above hgt ho).1
  rw [decorate_nei hb hbR hκ hinj hfresh hgt,Set.encard_coe_eq_coe_finsetCard,
    Finset.card_union_of_disjoint hd2,Finset.card_union_of_disjoint hd1,card_children,card_parents hgt]

/-- A finite certificate is a list of seed labels. Every frozen index has already met its degree;
the auxiliary indices have degrees that can be filled from the tail. -/
def Seed (a : ℕ → ℕ) (N B : ℕ) (b : ℕ → ℕ) : Prop :=
  N ≤ B ∧ (∀ i ≥ B, b i = 1) ∧ (∀ i, 0 < b i ∧ ¬ (b i).Prime) ∧
  (∀ i < N, b i = a i) ∧ (∀ i, (older b (B+2) i).card ≤ i) ∧
  (∀ i < N, (older b (B+2) i).card = i)

theorem older_empty {b : ℕ → ℕ} {R i : ℕ} (hi : b i = 1) : older b R i = ∅ := by
  simp [older,hi]

theorem seed_extends {a b : ℕ → ℕ} {N B : ℕ} (h : Seed a N B b) :
    ∃ f, Valid f ∧ ∀ i < N, f i = a i := by
  obtain ⟨hNB,hB,hb,hab,hle,heq⟩ := h
  let R := B+2
  let c := fun i => i - (older b R i).card - (if R ≤ i then 1 else 0)
  have hc : ∀ i ≥ B, c i = i - (if R ≤ i then 1 else 0) := by
    intro i hi
    simp [c,older_empty (hB i hi)]
  have hgtR : R < start c R R := by
    have hc' : c (B+1) = B+1 := by rw [hc _ (by omega),if_neg (by dsimp [R];omega)]; omega
    have hs : R ≤ start c R (B+1) := by simp [start]
    change R < start c R ((B+1)+1)
    rw [start_succ,hc'];omega
  have hgt : ∀ i, i < start c R i := by
    intro i
    rcases lt_or_ge i R with h | h
    · exact h.trans_le (by simp [start])
    · induction i, h using Nat.le_induction with
      | base => exact hgtR
      | succ i hi ih =>
        rw [start_succ,hc i (by dsimp [R] at hi;omega),if_pos hi]
        dsimp [R] at hi
        omega
  let M := (Finset.range B).sup b + 2
  let κ := fun t => Nat.nth Nat.Prime (M+t)
  have hκ : ∀ t, (κ t).Prime := fun t => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hinj : Function.Injective κ := fun x y h => Nat.add_left_cancel
    ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h)
  have hbt : ∀ i, b i < M := by
    intro i
    by_cases h : i < B
    · have h' : b i ≤ (Finset.range B).sup b := Finset.le_sup (Finset.mem_range.mpr h)
      dsimp [M];omega
    · rw [hB _ (by omega)]
      dsimp [M];omega
  have hfresh : ∀ t i, ¬ κ t ∣ b i := by
    intro t i hd
    have ht := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (M+t)
    have hl := Nat.le_of_dvd (hb i).1 hd
    change Nat.nth Nat.Prime (M+t) ≤ b i at hl
    exact (Nat.not_le_of_lt ((hbt i).trans_le ((Nat.le_add_right M t).trans ht))) hl
  let f := decorate b κ (labels c R)
  have hR : ∀ i ≥ R, b i = 1 := fun i hi => hB i (by dsimp [R] at hi;omega)
  refine ⟨f,⟨fun i => ⟨decorate_pos (fun j => (hb j).1) hκ i,
    decorate_not_prime (fun j => (hb j).2) i⟩,?_⟩,?_⟩
  · intro i
    change (Nei f i).encard = ↑i
    rw [show (Nei f i).encard = _ from decorate_degree (fun j => (hb j).1) hR hκ hinj hfresh hgt i]
    congr 1
    by_cases hi : R ≤ i
    · rw [if_pos hi,older_empty (hR i hi),Finset.card_empty,hc i (by dsimp [R] at hi;omega),if_pos hi]
      dsimp [R] at hi;omega
    · have hh := hle i
      change (older b R i).card ≤ i at hh
      simp only [c,if_neg hi,Nat.sub_zero,Nat.add_zero]
      omega
  · intro i hi
    have hR' : ¬ R ≤ i := by dsimp [R];omega
    have hcz : c i = 0 := by simp [c,R,heq i hi]
    have hch : children c R i = ∅ := Finset.card_eq_zero.mp (by rw [card_children,hcz])
    simp [f,decorate,labels,hR',hch,hab i hi]

theorem neighbors_bounded {f : ℕ → ℕ} (hf : Valid f) (N : ℕ) :
    ∃ B, N ≤ B ∧ ∀ i < N, ∀ j ∈ Nei f i, j < B := by
  induction N with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ N ih =>
    obtain ⟨B,hB,hNe⟩ := ih
    have hc : (Nei f N).encard ≠ ⊤ := by rw [show (Nei f N).encard = ↑N from hf.2 N];simp
    obtain ⟨D,hD⟩ := (Set.encard_ne_top_iff.mp hc).bddAbove
    refine ⟨max B D + 1,by omega,?_⟩
    intro i hi j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · have := hNe i hi j hj;omega
    · have : j ≤ D := hD hj
      omega

theorem finite_seed_iff (a : ℕ → ℕ) (N : ℕ) :
    (∃ f, Valid f ∧ ∀ i < N, f i = a i) ↔ ∃ B b, Seed a N B b := by
  refine ⟨?_,fun ⟨_,_,h⟩ => seed_extends h⟩
  rintro ⟨f,hf,ha⟩
  obtain ⟨B,hB,hD⟩ := neighbors_bounded hf N
  let b := fun i => if i < B then f i else 1
  have hb : ∀ i < B, b i = f i := fun i hi => if_pos hi
  have htail : ∀ i ≥ B, b i = 1 := fun i hi => if_neg (by omega)
  have hsub : ∀ i < B, (↑(older b (B+2) i) : Set ℕ) ⊆ Nei f i := by
    intro i hi j hj
    have hh := (Finset.mem_filter.mp hj).2
    by_cases h : j < B
    · exact ⟨hh.1,by simpa [hb j h,hb i hi] using hh.2⟩
    · have hs := hh.2
      simp [htail j (by omega)] at hs
  refine ⟨B,b,hB,htail,?_,fun i hi => (hb i (hi.trans_le hB)).trans (ha i hi),?_,?_⟩
  · intro i
    by_cases h : i < B
    · exact hb i h ▸ hf.1 i
    · simp [htail i (by omega),Nat.not_prime_one]
  · intro i
    by_cases h : i < B
    · have hc := Set.encard_le_encard (hsub i h)
      rw [Set.encard_coe_eq_coe_finsetCard,show (Nei f i).encard = ↑i from hf.2 i] at hc
      exact_mod_cast hc
    · simp [older_empty (htail i (by omega))]
  · intro i hi
    have h : (↑(older b (B+2) i) : Set ℕ) = Nei f i := by
      refine Set.Subset.antisymm (hsub i (hi.trans_le hB)) ?_
      intro j hj
      have hh := hD i hi j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hj.1,
        by simpa [hb j hh,hb i (hi.trans_le hB)] using hj.2⟩
    have h' := congrArg Set.encard h
    rw [Set.encard_coe_eq_coe_finsetCard,show (Nei f i).encard = ↑i from hf.2 i] at h'
    exact_mod_cast h'

def listed (l : List ℕ) (i : ℕ) : ℕ := l[i]?.getD 1

theorem listed_above {l : List ℕ} {i : ℕ} (h : l.length ≤ i) : listed l i = 1 := by
  simp [listed,List.getElem?_eq_none h]

def terms : List ℕ := [1, 4, 6, 15, 35, 55, 91, 119, 187, 209, 247, 253, 299, 377, 403, 527, 589, 629, 697, 703, 779, 817, 893, 989, 1081, 1219, 1357, 1403, 1537, 1643, 1769, 1891, 1943, 2059, 2077, 2117, 2201, 2263, 2291, 2407]

def seedArray : Array ℕ := #[1, 4, 6, 15, 35, 55, 91, 119, 187, 209, 247, 253, 299, 377, 403, 527, 589, 629, 697, 703, 779, 817, 893, 989, 1081, 1219, 1357, 1403, 1537, 1643, 1769, 1891, 1943, 2059, 2077, 2117, 2201, 2263, 2291, 2407, 961, 1681, 1681, 1681, 1681, 1681, 1681, 1681, 1681, 1681, 1681, 1681, 2209, 2209, 3481, 3481, 3481, 3481, 3481, 6241, 6241, 6241, 6241, 6241, 6241, 6241, 6241, 6241, 6241, 6241, 6241, 6241, 6241, 6241, 6241, 6241, 6889, 6889, 6889, 6889, 6889, 6889, 6889, 6889, 6889, 6889, 6889, 6889, 6889, 6889, 6889, 6889, 6889, 4313929, 5121169, 414229138788432762601, 414229138788432762601, 519840775200289, 2800437442797676081, 2800437442797676081, 2800437442797676081, 2800437442797676081, 2800437442797676081, 2800437442797676081, 927008425693267441969, 927008425693267441969, 7359053633997795651769, 7359053633997795651769, 704967280865150209, 169012846243444339923221176072601209, 169012846243444339923221176072601209, 169012846243444339923221176072601209, 169012846243444339923221176072601209, 169012846243444339923221176072601209, 169012846243444339923221176072601209, 169012846243444339923221176072601209, 169012846243444339923221176072601209, 169012846243444339923221176072601209, 169012846243444339923221176072601209, 169012846243444339923221176072601209, 6375706344626630025193292839441]

def factorArray : Array ℕ := #[1, 2, 2, 3, 5, 5, 7, 7, 11, 11, 13, 11, 13, 13, 13, 17, 19, 17, 17, 19, 19, 19, 19, 23, 23, 23, 23, 23, 29, 31, 29, 31, 29, 29, 31, 29, 31, 31, 29, 29, 31, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 47, 47, 59, 59, 59, 59, 59, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 2077, 2263, 20352619949, 20352619949, 22800017, 1673450759, 1673450759, 1673450759, 1673450759, 1673450759, 1673450759, 30446813063, 30446813063, 85784926613, 85784926613, 839623297, 411111719905239797, 411111719905239797, 411111719905239797, 411111719905239797, 411111719905239797, 411111719905239797, 411111719905239797, 411111719905239797, 411111719905239797, 411111719905239797, 411111719905239797, 2525016107795479]

def seedNumbers (i : ℕ) : ℕ := seedArray[i]?.getD 1

theorem seedNumbers_tail (i : ℕ) (hi : 121 ≤ i) : seedNumbers i = 1 := by
  have hh : seedArray.size ≤ i := hi
  simp [seedNumbers,Array.getElem?_eq_none hh]

set_option maxRecDepth 8192 in
theorem seedNumbers_ok (i : ℕ) : 0 < seedNumbers i ∧ ¬ (seedNumbers i).Prime := by
  by_cases hi : i < 121
  · have h : ∀ j : Fin 121, seedNumbers j = 1 ∨
        (1 < factorArray[j.val]?.getD 1 ∧ factorArray[j.val]?.getD 1 < seedNumbers j ∧
        factorArray[j.val]?.getD 1 ∣ seedNumbers j) := by decide
    rcases h ⟨i,hi⟩ with he | ⟨hpos,hlt,hd⟩
    · change seedNumbers i = 1 at he
      simp [he,Nat.not_prime_one]
    · change _ < seedNumbers i at hlt
      refine ⟨by omega,fun hp => ?_⟩
      rcases hp.eq_one_or_self_of_dvd _ hd with h | h <;> omega
  · simp [seedNumbers_tail i (by omega),Nat.not_prime_one]

set_option maxRecDepth 8192 in
theorem seedNumbers_initial (i : ℕ) (hi : i < 40) : seedNumbers i = listed terms i := by
  have h : ∀ j : Fin 40, seedNumbers j = listed terms j := by decide
  exact h ⟨_,hi⟩

set_option maxRecDepth 8192 in
private theorem seed_degree_0 : ∀ j : Fin 8,
    (older seedNumbers 123 (0+j)).card ≤ 0+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_degree_8 : ∀ j : Fin 8,
    (older seedNumbers 123 (8+j)).card ≤ 8+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_degree_16 : ∀ j : Fin 8,
    (older seedNumbers 123 (16+j)).card ≤ 16+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_degree_24 : ∀ j : Fin 8,
    (older seedNumbers 123 (24+j)).card ≤ 24+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_degree_32 : ∀ j : Fin 8,
    (older seedNumbers 123 (32+j)).card ≤ 32+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_degree_40 : ∀ j : Fin 8,
    (older seedNumbers 123 (40+j)).card ≤ 40+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_degree_48 : ∀ j : Fin 8,
    (older seedNumbers 123 (48+j)).card ≤ 48+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_degree_56 : ∀ j : Fin 8,
    (older seedNumbers 123 (56+j)).card ≤ 56+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_degree_64 : ∀ j : Fin 8,
    (older seedNumbers 123 (64+j)).card ≤ 64+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_degree_72 : ∀ j : Fin 8,
    (older seedNumbers 123 (72+j)).card ≤ 72+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_degree_80 : ∀ j : Fin 8,
    (older seedNumbers 123 (80+j)).card ≤ 80+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_degree_88 : ∀ j : Fin 8,
    (older seedNumbers 123 (88+j)).card ≤ 88+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_degree_96 : ∀ j : Fin 8,
    (older seedNumbers 123 (96+j)).card ≤ 96+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_degree_104 : ∀ j : Fin 8,
    (older seedNumbers 123 (104+j)).card ≤ 104+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_degree_112 : ∀ j : Fin 8,
    (older seedNumbers 123 (112+j)).card ≤ 112+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_degree_120 : ∀ j : Fin 1,
    (older seedNumbers 123 (120+j)).card ≤ 120+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_exact_0 : ∀ j : Fin 8,
    (older seedNumbers 123 (0+j)).card = 0+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_exact_8 : ∀ j : Fin 8,
    (older seedNumbers 123 (8+j)).card = 8+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_exact_16 : ∀ j : Fin 8,
    (older seedNumbers 123 (16+j)).card = 16+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_exact_24 : ∀ j : Fin 8,
    (older seedNumbers 123 (24+j)).card = 24+j := by decide

set_option maxRecDepth 8192 in
private theorem seed_exact_32 : ∀ j : Fin 8,
    (older seedNumbers 123 (32+j)).card = 32+j := by decide

theorem initial_seed : Seed (listed terms) 40 121 seedNumbers := by
  have hd : ∀ i : Fin 121, (older seedNumbers 123 i).card ≤ i := by
    intro i
    obtain ⟨i,hi⟩ := i
    change (older seedNumbers 123 i).card ≤ i
    by_cases h0 : i < 8
    · have h := seed_degree_0 ⟨i-0,by omega⟩
      change (older seedNumbers 123 (0+(i-0))).card ≤ 0+(i-0) at h
      simpa only [show 0+(i-0)=i by omega] using h
    by_cases h8 : i < 16
    · have h := seed_degree_8 ⟨i-8,by omega⟩
      change (older seedNumbers 123 (8+(i-8))).card ≤ 8+(i-8) at h
      simpa only [show 8+(i-8)=i by omega] using h
    by_cases h16 : i < 24
    · have h := seed_degree_16 ⟨i-16,by omega⟩
      change (older seedNumbers 123 (16+(i-16))).card ≤ 16+(i-16) at h
      simpa only [show 16+(i-16)=i by omega] using h
    by_cases h24 : i < 32
    · have h := seed_degree_24 ⟨i-24,by omega⟩
      change (older seedNumbers 123 (24+(i-24))).card ≤ 24+(i-24) at h
      simpa only [show 24+(i-24)=i by omega] using h
    by_cases h32 : i < 40
    · have h := seed_degree_32 ⟨i-32,by omega⟩
      change (older seedNumbers 123 (32+(i-32))).card ≤ 32+(i-32) at h
      simpa only [show 32+(i-32)=i by omega] using h
    by_cases h40 : i < 48
    · have h := seed_degree_40 ⟨i-40,by omega⟩
      change (older seedNumbers 123 (40+(i-40))).card ≤ 40+(i-40) at h
      simpa only [show 40+(i-40)=i by omega] using h
    by_cases h48 : i < 56
    · have h := seed_degree_48 ⟨i-48,by omega⟩
      change (older seedNumbers 123 (48+(i-48))).card ≤ 48+(i-48) at h
      simpa only [show 48+(i-48)=i by omega] using h
    by_cases h56 : i < 64
    · have h := seed_degree_56 ⟨i-56,by omega⟩
      change (older seedNumbers 123 (56+(i-56))).card ≤ 56+(i-56) at h
      simpa only [show 56+(i-56)=i by omega] using h
    by_cases h64 : i < 72
    · have h := seed_degree_64 ⟨i-64,by omega⟩
      change (older seedNumbers 123 (64+(i-64))).card ≤ 64+(i-64) at h
      simpa only [show 64+(i-64)=i by omega] using h
    by_cases h72 : i < 80
    · have h := seed_degree_72 ⟨i-72,by omega⟩
      change (older seedNumbers 123 (72+(i-72))).card ≤ 72+(i-72) at h
      simpa only [show 72+(i-72)=i by omega] using h
    by_cases h80 : i < 88
    · have h := seed_degree_80 ⟨i-80,by omega⟩
      change (older seedNumbers 123 (80+(i-80))).card ≤ 80+(i-80) at h
      simpa only [show 80+(i-80)=i by omega] using h
    by_cases h88 : i < 96
    · have h := seed_degree_88 ⟨i-88,by omega⟩
      change (older seedNumbers 123 (88+(i-88))).card ≤ 88+(i-88) at h
      simpa only [show 88+(i-88)=i by omega] using h
    by_cases h96 : i < 104
    · have h := seed_degree_96 ⟨i-96,by omega⟩
      change (older seedNumbers 123 (96+(i-96))).card ≤ 96+(i-96) at h
      simpa only [show 96+(i-96)=i by omega] using h
    by_cases h104 : i < 112
    · have h := seed_degree_104 ⟨i-104,by omega⟩
      change (older seedNumbers 123 (104+(i-104))).card ≤ 104+(i-104) at h
      simpa only [show 104+(i-104)=i by omega] using h
    by_cases h112 : i < 120
    · have h := seed_degree_112 ⟨i-112,by omega⟩
      change (older seedNumbers 123 (112+(i-112))).card ≤ 112+(i-112) at h
      simpa only [show 112+(i-112)=i by omega] using h
    by_cases h120 : i < 121
    · have h := seed_degree_120 ⟨i-120,by omega⟩
      change (older seedNumbers 123 (120+(i-120))).card ≤ 120+(i-120) at h
      simpa only [show 120+(i-120)=i by omega] using h
    omega
  have he : ∀ i : Fin 40, (older seedNumbers 123 i).card = i := by
    intro i
    obtain ⟨i,hi⟩ := i
    change (older seedNumbers 123 i).card = i
    by_cases h0 : i < 8
    · have h := seed_exact_0 ⟨i-0,by omega⟩
      change (older seedNumbers 123 (0+(i-0))).card = 0+(i-0) at h
      simpa only [show 0+(i-0)=i by omega] using h
    by_cases h8 : i < 16
    · have h := seed_exact_8 ⟨i-8,by omega⟩
      change (older seedNumbers 123 (8+(i-8))).card = 8+(i-8) at h
      simpa only [show 8+(i-8)=i by omega] using h
    by_cases h16 : i < 24
    · have h := seed_exact_16 ⟨i-16,by omega⟩
      change (older seedNumbers 123 (16+(i-16))).card = 16+(i-16) at h
      simpa only [show 16+(i-16)=i by omega] using h
    by_cases h24 : i < 32
    · have h := seed_exact_24 ⟨i-24,by omega⟩
      change (older seedNumbers 123 (24+(i-24))).card = 24+(i-24) at h
      simpa only [show 24+(i-24)=i by omega] using h
    by_cases h32 : i < 40
    · have h := seed_exact_32 ⟨i-32,by omega⟩
      change (older seedNumbers 123 (32+(i-32))).card = 32+(i-32) at h
      simpa only [show 32+(i-32)=i by omega] using h
    omega
  refine ⟨by decide,seedNumbers_tail,seedNumbers_ok,seedNumbers_initial,?_,?_⟩
  · intro i
    by_cases h : i < 121
    · exact hd ⟨_,h⟩
    · simp [older_empty (seedNumbers_tail i (by omega))]
  · exact fun i hi => he ⟨_,hi⟩

theorem initial_extends : ∃ f, Valid f ∧ ∀ i < 40, f i = listed terms i := seed_extends initial_seed

/-- This predicate has only finitely many checks for a specified witness list. -/
def ListSeed (a : ℕ → ℕ) (N : ℕ) (l : List ℕ) : Prop :=
  N ≤ l.length ∧ (∀ i : Fin l.length, 0 < listed l i ∧ ¬ (listed l i).Prime) ∧
  (∀ i : Fin N, listed l i = a i) ∧
  (∀ i : Fin l.length, (older (listed l) (l.length+2) i).card ≤ i) ∧
  (∀ i : Fin N, (older (listed l) (l.length+2) i).card = i)

instance (a : ℕ → ℕ) (N : ℕ) (l : List ℕ) : Decidable (ListSeed a N l) := by
  unfold ListSeed
  infer_instance

theorem finite_list_iff (a : ℕ → ℕ) (N : ℕ) :
    (∃ f, Valid f ∧ ∀ i < N, f i = a i) ↔ ∃ l, ListSeed a N l := by
  rw [finite_seed_iff]
  constructor
  · rintro ⟨B,b,h⟩
    let l := List.ofFn (fun j : Fin B => b j)
    have hlen : l.length = B := by simp [l]
    have he : listed l = b := by
      funext i
      by_cases hi : i < B
      · simp [listed,l,hi]
      · rw [listed_above (by omega),h.2.1 i (by omega)]
    obtain ⟨hNB,_,hpos,hab,hle,heq⟩ := h
    refine ⟨l,?_⟩
    unfold ListSeed
    rw [he,hlen]
    exact ⟨hNB,fun j => hpos j,fun j => hab j j.isLt,fun j => hle j,fun j => heq j j.isLt⟩
  · rintro ⟨l,hNB,hpos,hab,hle,heq⟩
    refine ⟨l.length,listed l,hNB,fun _ hi => listed_above hi,?_,fun i hi => hab ⟨i,hi⟩,?_,fun i hi => heq ⟨i,hi⟩⟩
    · intro i
      by_cases hi : i < l.length
      · exact hpos ⟨_,hi⟩
      · simp [listed_above (by omega : l.length ≤ i),Nat.not_prime_one]
    · intro i
      by_cases hi : i < l.length
      · exact hle ⟨_,hi⟩
      · simp [older_empty (listed_above (by omega : l.length ≤ i))]

/-- A finite list certifies that the prefix a[0],...,a[n-1] admits next value v. -/
def Candidate (a : ℕ → ℕ) (n v : ℕ) : Prop :=
  ∃ l, ListSeed (fun j => if j = n then v else a j) (n+1) l

theorem candidate_iff (a : ℕ → ℕ) (n v : ℕ) : Candidate a n v ↔
    ∃ f, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = v := by
  unfold Candidate
  rw [← finite_list_iff]
  constructor
  · rintro ⟨f,hf,h⟩
    exact ⟨f,hf,fun i hi => by simpa [hi.ne] using h i (by omega),by simpa using h n (by omega)⟩
  · rintro ⟨f,hf,h,hv⟩
    refine ⟨f,hf,fun i hi => ?_⟩
    by_cases he : i = n
    · simpa [he] using hv
    · simpa [he] using h i (by omega)


theorem neighbors_finite {f : ℕ → ℕ} (hf : Valid f) (i : ℕ) : (Nei f i).Finite := by
  apply Set.encard_ne_top_iff.mp
  rw [show (Nei f i).encard = ↑i from hf.2 i]
  simp

noncomputable def neighbors {f : ℕ → ℕ} (hf : Valid f) (i : ℕ) := (neighbors_finite hf i).toFinset

@[simp] theorem mem_neighbors {f : ℕ → ℕ} (hf : Valid f) {i j : ℕ} :
    j ∈ neighbors hf i ↔ j ≠ i ∧ 1 < (f j).gcd (f i) := by
  simp [neighbors,Nei]

theorem card_neighbors {f : ℕ → ℕ} (hf : Valid f) (i : ℕ) : (neighbors hf i).card = i := by
  have he : (↑(neighbors hf i) : Set ℕ) = Nei f i := by simp [neighbors]
  have hc := congrArg Set.encard he
  rw [Set.encard_coe_eq_coe_finsetCard,show (Nei f i).encard = ↑i from hf.2 i] at hc
  exact_mod_cast hc

theorem older_subset {f : ℕ → ℕ} (hf : Valid f) (N i : ℕ) : older f N i ⊆ neighbors hf i :=
  fun _ hj => (mem_neighbors hf).mpr (Finset.mem_filter.mp hj).2

theorem older_le {f : ℕ → ℕ} (hf : Valid f) (N i : ℕ) : (older f N i).card ≤ i :=
  (Finset.card_le_card (older_subset hf N i)).trans_eq (card_neighbors hf i)

noncomputable def outside {f : ℕ → ℕ} (hf : Valid f) (N i : ℕ) := neighbors hf i \ older f N i

@[simp] theorem card_outside {f : ℕ → ℕ} (hf : Valid f) (N i : ℕ) :
    (outside hf N i).card = i - (older f N i).card := by
  rw [outside,Finset.card_sdiff_of_subset (older_subset hf N i),card_neighbors]

theorem mem_outside {f : ℕ → ℕ} (hf : Valid f) {N i j : ℕ} :
    j ∈ outside hf N i ↔ N ≤ j ∧ j ≠ i ∧ 1 < (f j).gcd (f i) := by
  simp only [outside,Finset.mem_sdiff,mem_neighbors,older,Finset.mem_filter,Finset.mem_range]
  omega

/-- Cover all prime divisors of the candidate by earlier vertices. Their remaining degrees bound
the number of new neighbours available to the candidate. -/
theorem cover_bound {f : ℕ → ℕ} (hf : Valid f) {N n : ℕ} (T : Finset ℕ)
    (hT : ∀ i ∈ T, i < N) (hcover : ∀ p ∈ (f n).primeFactors, ∃ i ∈ T, p ∣ f i) :
    n - (older f N n).card ≤ ∑ i ∈ T, (i - (older f N i).card) := by
  have hsub : outside hf N n ⊆ T.biUnion (outside hf N) := by
    intro j hj
    obtain ⟨hj,_,hs⟩ := (mem_outside hf).mp hj
    obtain ⟨p,hp,hpj,hpn⟩ := (gcd_gt_iff (hf.1 j).1).mp hs
    obtain ⟨i,hi,hpi⟩ := hcover p (Nat.mem_primeFactors.mpr ⟨hp,hpn,(hf.1 n).1.ne'⟩)
    exact Finset.mem_biUnion.mpr ⟨i,hi,(mem_outside hf).mpr ⟨hj,(Nat.ne_of_lt ((hT i hi).trans_le hj)).symm,
      (gcd_gt_iff (hf.1 j).1).mpr ⟨p,hp,hpj,hpi⟩⟩⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
  simpa only [card_outside] using hc

def oldCounts : Array (Array ℕ) := #[#[],
  #[0],
  #[0, 0],
  #[0, 1, 1],
  #[0, 1, 2, 1],
  #[0, 1, 2, 2, 1],
  #[0, 1, 2, 3, 2, 2],
  #[0, 1, 2, 3, 3, 2, 1],
  #[0, 1, 2, 3, 4, 2, 2, 2],
  #[0, 1, 2, 3, 4, 3, 2, 3, 2],
  #[0, 1, 2, 3, 4, 4, 2, 3, 3, 2],
  #[0, 1, 2, 3, 4, 4, 3, 3, 3, 3, 2],
  #[0, 1, 2, 3, 4, 5, 3, 3, 4, 4, 2, 3],
  #[0, 1, 2, 3, 4, 5, 4, 3, 4, 4, 3, 4, 3],
  #[0, 1, 2, 3, 4, 5, 5, 3, 4, 4, 4, 4, 4, 3],
  #[0, 1, 2, 3, 4, 5, 6, 3, 4, 4, 5, 4, 5, 4, 4],
  #[0, 1, 2, 3, 4, 5, 6, 4, 5, 4, 5, 4, 5, 4, 5, 3],
  #[0, 1, 2, 3, 4, 5, 6, 4, 5, 5, 6, 4, 5, 4, 6, 4, 4],
  #[0, 1, 2, 3, 4, 5, 6, 5, 6, 5, 6, 4, 5, 4, 6, 5, 4, 3],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 5, 6, 4, 5, 4, 6, 6, 4, 4, 4],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 6, 7, 4, 5, 4, 6, 6, 5, 5, 4, 4],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 4, 5, 4, 6, 6, 6, 5, 5, 5, 5],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 8, 9, 4, 5, 4, 6, 6, 7, 5, 5, 6, 6, 5],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 9, 10, 4, 5, 4, 6, 6, 8, 5, 5, 7, 7, 6, 6],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 9, 10, 5, 6, 4, 6, 6, 8, 5, 5, 7, 7, 7, 6, 3],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 9, 10, 6, 7, 4, 6, 6, 8, 5, 5, 7, 7, 7, 7, 4, 4],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 9, 10, 7, 8, 4, 6, 6, 8, 5, 5, 7, 7, 7, 7, 5, 5, 4],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 9, 10, 8, 9, 4, 6, 6, 8, 5, 5, 7, 7, 7, 7, 6, 6, 5, 5],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 9, 10, 9, 10, 4, 6, 6, 8, 5, 5, 7, 7, 7, 7, 7, 7, 6, 6, 6],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 9, 10, 9, 10, 5, 6, 6, 8, 5, 5, 7, 7, 7, 7, 7, 7, 7, 6, 6, 2],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 9, 10, 9, 10, 5, 7, 7, 9, 5, 5, 7, 7, 7, 7, 7, 7, 8, 6, 6, 3, 5],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 9, 10, 9, 10, 6, 7, 7, 9, 5, 5, 7, 7, 7, 7, 7, 7, 8, 6, 7, 4, 5, 3],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 9, 10, 9, 10, 6, 8, 8, 10, 5, 5, 7, 7, 7, 7, 7, 7, 8, 6, 8, 4, 6, 4, 6],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 9, 10, 9, 10, 7, 8, 8, 10, 5, 5, 7, 7, 7, 7, 7, 7, 8, 6, 8, 5, 6, 5, 6, 3],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 9, 10, 9, 10, 8, 8, 8, 10, 5, 5, 7, 7, 7, 7, 7, 7, 8, 6, 8, 6, 6, 6, 6, 4, 4],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 9, 10, 9, 10, 8, 9, 9, 11, 5, 5, 7, 7, 7, 7, 7, 7, 8, 6, 8, 6, 7, 6, 7, 5, 4, 6],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 9, 10, 9, 10, 9, 9, 9, 11, 5, 5, 7, 7, 7, 7, 7, 7, 8, 6, 8, 7, 7, 7, 7, 6, 5, 6, 5],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 9, 10, 9, 10, 9, 10, 10, 12, 5, 5, 7, 7, 7, 7, 7, 7, 8, 6, 8, 7, 8, 7, 8, 6, 6, 7, 5, 7],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 9, 10, 9, 10, 9, 11, 11, 13, 5, 5, 7, 7, 7, 7, 7, 7, 8, 6, 8, 7, 9, 7, 9, 6, 6, 8, 6, 8, 8],
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 9, 10, 9, 10, 10, 11, 11, 13, 5, 5, 7, 7, 7, 7, 7, 7, 8, 6, 8, 8, 9, 8, 9, 7, 7, 8, 7, 8, 8, 6]]

def storedCount (n i : ℕ) : ℕ := ((oldCounts[n]?).getD #[])[i]?.getD 0

set_option maxRecDepth 8192 in
private theorem counts_0 : ∀ i : Fin 0, storedCount 0 i = (older (listed terms) 0 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_1 : ∀ i : Fin 1, storedCount 1 i = (older (listed terms) 1 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_2 : ∀ i : Fin 2, storedCount 2 i = (older (listed terms) 2 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_3 : ∀ i : Fin 3, storedCount 3 i = (older (listed terms) 3 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_4 : ∀ i : Fin 4, storedCount 4 i = (older (listed terms) 4 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_5 : ∀ i : Fin 5, storedCount 5 i = (older (listed terms) 5 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_6 : ∀ i : Fin 6, storedCount 6 i = (older (listed terms) 6 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_7 : ∀ i : Fin 7, storedCount 7 i = (older (listed terms) 7 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_8 : ∀ i : Fin 8, storedCount 8 i = (older (listed terms) 8 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_9 : ∀ i : Fin 9, storedCount 9 i = (older (listed terms) 9 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_10 : ∀ i : Fin 10, storedCount 10 i = (older (listed terms) 10 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_11 : ∀ i : Fin 11, storedCount 11 i = (older (listed terms) 11 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_12 : ∀ i : Fin 12, storedCount 12 i = (older (listed terms) 12 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_13 : ∀ i : Fin 13, storedCount 13 i = (older (listed terms) 13 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_14 : ∀ i : Fin 14, storedCount 14 i = (older (listed terms) 14 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_15 : ∀ i : Fin 15, storedCount 15 i = (older (listed terms) 15 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_16 : ∀ i : Fin 16, storedCount 16 i = (older (listed terms) 16 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_17 : ∀ i : Fin 17, storedCount 17 i = (older (listed terms) 17 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_18 : ∀ i : Fin 18, storedCount 18 i = (older (listed terms) 18 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_19 : ∀ i : Fin 19, storedCount 19 i = (older (listed terms) 19 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_20 : ∀ i : Fin 20, storedCount 20 i = (older (listed terms) 20 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_21 : ∀ i : Fin 21, storedCount 21 i = (older (listed terms) 21 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_22 : ∀ i : Fin 22, storedCount 22 i = (older (listed terms) 22 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_23 : ∀ i : Fin 23, storedCount 23 i = (older (listed terms) 23 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_24 : ∀ i : Fin 24, storedCount 24 i = (older (listed terms) 24 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_25 : ∀ i : Fin 25, storedCount 25 i = (older (listed terms) 25 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_26 : ∀ i : Fin 26, storedCount 26 i = (older (listed terms) 26 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_27 : ∀ i : Fin 27, storedCount 27 i = (older (listed terms) 27 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_28 : ∀ i : Fin 28, storedCount 28 i = (older (listed terms) 28 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_29 : ∀ i : Fin 29, storedCount 29 i = (older (listed terms) 29 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_30 : ∀ i : Fin 30, storedCount 30 i = (older (listed terms) 30 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_31 : ∀ i : Fin 31, storedCount 31 i = (older (listed terms) 31 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_32 : ∀ i : Fin 32, storedCount 32 i = (older (listed terms) 32 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_33 : ∀ i : Fin 33, storedCount 33 i = (older (listed terms) 33 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_34 : ∀ i : Fin 34, storedCount 34 i = (older (listed terms) 34 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_35 : ∀ i : Fin 35, storedCount 35 i = (older (listed terms) 35 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_36 : ∀ i : Fin 36, storedCount 36 i = (older (listed terms) 36 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_37 : ∀ i : Fin 37, storedCount 37 i = (older (listed terms) 37 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_38 : ∀ i : Fin 38, storedCount 38 i = (older (listed terms) 38 i).card := by decide

set_option maxRecDepth 8192 in
private theorem counts_39 : ∀ i : Fin 39, storedCount 39 i = (older (listed terms) 39 i).card := by decide

theorem storedCount_eq : ∀ n i : Fin 40, i < n → storedCount n i = (older (listed terms) n i).card := by
  rintro ⟨n,hn⟩ ⟨i,hi⟩ h
  change i < n at h
  change storedCount n i = (older (listed terms) n i).card
  interval_cases n
  · exact counts_0 ⟨i,h⟩
  · exact counts_1 ⟨i,h⟩
  · exact counts_2 ⟨i,h⟩
  · exact counts_3 ⟨i,h⟩
  · exact counts_4 ⟨i,h⟩
  · exact counts_5 ⟨i,h⟩
  · exact counts_6 ⟨i,h⟩
  · exact counts_7 ⟨i,h⟩
  · exact counts_8 ⟨i,h⟩
  · exact counts_9 ⟨i,h⟩
  · exact counts_10 ⟨i,h⟩
  · exact counts_11 ⟨i,h⟩
  · exact counts_12 ⟨i,h⟩
  · exact counts_13 ⟨i,h⟩
  · exact counts_14 ⟨i,h⟩
  · exact counts_15 ⟨i,h⟩
  · exact counts_16 ⟨i,h⟩
  · exact counts_17 ⟨i,h⟩
  · exact counts_18 ⟨i,h⟩
  · exact counts_19 ⟨i,h⟩
  · exact counts_20 ⟨i,h⟩
  · exact counts_21 ⟨i,h⟩
  · exact counts_22 ⟨i,h⟩
  · exact counts_23 ⟨i,h⟩
  · exact counts_24 ⟨i,h⟩
  · exact counts_25 ⟨i,h⟩
  · exact counts_26 ⟨i,h⟩
  · exact counts_27 ⟨i,h⟩
  · exact counts_28 ⟨i,h⟩
  · exact counts_29 ⟨i,h⟩
  · exact counts_30 ⟨i,h⟩
  · exact counts_31 ⟨i,h⟩
  · exact counts_32 ⟨i,h⟩
  · exact counts_33 ⟨i,h⟩
  · exact counts_34 ⟨i,h⟩
  · exact counts_35 ⟨i,h⟩
  · exact counts_36 ⟨i,h⟩
  · exact counts_37 ⟨i,h⟩
  · exact counts_38 ⟨i,h⟩
  · exact counts_39 ⟨i,h⟩

def lastCount (n x : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j => 1 < (listed terms j).gcd x)).card

def stepCount (n x i : ℕ) : ℕ :=
  if i = n then lastCount n x
  else storedCount n i + (if 1 < x.gcd (listed terms i) then 1 else 0)

theorem stepCount_eq {f : ℕ → ℕ} {n x i : ℕ} (hn : n < 40) (hi : i ≤ n)
    (hpre : ∀ j < n, f j = listed terms j) (hx : f n = x) :
    (older f (n+1) i).card = stepCount n x i := by
  rcases Nat.lt_or_eq_of_le hi with hlt | hei
  · have he : older f n i = older (listed terms) n i := by
      ext j
      simp only [older,Finset.mem_filter,Finset.mem_range]
      constructor <;> rintro ⟨hj,hji,hs⟩ <;> refine ⟨hj,hji,?_⟩
      · simpa [hpre j hj,hpre i hlt] using hs
      · simpa [hpre j hj,hpre i hlt] using hs
    have hc := storedCount_eq ⟨n,hn⟩ ⟨i,hlt.trans hn⟩ hlt
    change storedCount n i = _ at hc
    simp only [stepCount,if_neg hlt.ne,hc,← he]
    by_cases h : 1 < x.gcd (listed terms i)
    · have hset : older f (n+1) i = insert n (older f n i) := by
        ext j
        simp only [older,Finset.mem_filter,Finset.mem_range,Finset.mem_insert]
        by_cases hj : j = n
        · subst j
          simp [hlt.ne',hx,hpre i hlt,h]
        · omega
      rw [hset,Finset.card_insert_of_notMem (by simp [older]),if_pos h]
    · have hset : older f (n+1) i = older f n i := by
        ext j
        simp only [older,Finset.mem_filter,Finset.mem_range]
        by_cases hj : j = n
        · subst j
          simp [hx,hpre i hlt,h]
        · omega
      rw [hset,if_neg h,Nat.add_zero]
  · subst i
    have he : older f (n+1) n = (Finset.range n).filter (fun j => 1 < (listed terms j).gcd x) := by
      ext j
      simp only [older,Finset.mem_filter,Finset.mem_range]
      constructor
      · rintro ⟨hj,hne,hs⟩
        have h : j < n := by omega
        exact ⟨h,by simpa [hpre j h,hx] using hs⟩
      · rintro ⟨hj,hs⟩
        exact ⟨by omega,hj.ne,by simpa [hpre j hj,hx] using hs⟩
    simp [stepCount,he,lastCount]

def coverRows (z : ℕ) : Finset ℕ :=
  ([z % 21,z / 21].filter (fun i => 0 < i)).toFinset.image (fun i => i-1)

/-- Code zero uses primality or zero, codes 1..20 point to a saturated vertex, and higher codes
give up to two covering vertices. -/
def Reject (n x code : ℕ) : Prop :=
  if code = 0 then x = 0 ∨ x.Prime
  else if code ≤ 20 then code-1 < n ∧ code-1 < stepCount n x (code-1)
  else let T := coverRows (code-21)
       (∀ i ∈ T, i < n) ∧ x ∣ (∏ i ∈ T, listed terms i)^9 ∧
       (∑ i ∈ T, (i - stepCount n x i)) < n - stepCount n x n

instance (n x code : ℕ) : Decidable (Reject n x code) := by unfold Reject; infer_instance

theorem reject_sound {n x code : ℕ} (hn : n < 40) (h : Reject n x code) {f : ℕ → ℕ}
    (hf : Valid f) (hpre : ∀ j < n, f j = listed terms j) (hx : f n = x) : False := by
  unfold Reject at h
  split_ifs at h with hc hc'
  · exact h.elim (fun h => (hf.1 n).1.ne' (hx.trans h)) (fun h => (hf.1 n).2 (hx ▸ h))
  · have hd := older_le hf (n+1) (code-1)
    rw [stepCount_eq hn h.1.le hpre hx] at hd
    exact (Nat.not_lt_of_ge hd) h.2
  · let T := coverRows (code-21)
    obtain ⟨hT,hdiv,hsum⟩ := h
    have hcover : ∀ p ∈ (f n).primeFactors, ∃ i ∈ T, p ∣ f i := by
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hd : p ∣ x := hx ▸ Nat.dvd_of_mem_primeFactors hp
      obtain ⟨j,hj,hj'⟩ := (hprime.prime.dvd_finsetProd_iff (listed terms)).mp (hprime.dvd_of_dvd_pow (hd.trans hdiv))
      exact ⟨j,hj,hpre j (hT j hj) ▸ hj'⟩
    have bound := cover_bound hf (N := n+1) (n := n) T (fun i hi => (hT i hi).trans (Nat.lt_succ_self _)) hcover
    rw [stepCount_eq hn le_rfl hpre hx] at bound
    have he : ∑ i ∈ T, (i - (older f (n+1) i).card) = ∑ i ∈ T, (i - stepCount n x i) :=
      Finset.sum_congr rfl fun i hi => by rw [stepCount_eq hn (hT i hi).le hpre hx]
    rw [he] at bound
    exact (Nat.not_lt_of_ge bound) hsum

theorem semiprime_below_cube {x lo : ℕ} (hx : 1 < x) (hcp : ¬ x.Prime) (hb : x < lo^3)
    (hsmall : ∀ p, p.Prime → p ∣ x → lo ≤ p) :
    ∃ p q, p.Prime ∧ q.Prime ∧ lo ≤ p ∧ p ≤ q ∧ x = p*q := by
  obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
  have hlo := hsmall p hp hpx
  obtain ⟨u,hu⟩ := hpx
  have hu1 : u ≠ 1 := by rintro rfl; simp_all
  obtain ⟨q,hq,hqu⟩ := Nat.exists_prime_and_dvd hu1
  have hqx : q ∣ x := hqu.trans (hu ▸ dvd_mul_left u p)
  have hlo' := hsmall q hq hqx
  obtain ⟨r,hr⟩ := hqu
  have hr1 : r = 1 := by
    by_contra hn
    obtain ⟨t,ht,htr⟩ := Nat.exists_prime_and_dvd hn
    have htx : t ∣ x := htr.trans ((hr ▸ dvd_mul_left r q).trans (hu ▸ dvd_mul_left u p))
    have hlo'' := hsmall t ht htx
    have hrpos : 0 < r := by
      by_contra! hz
      have : r=0 := by omega
      simp_all
    have hlor := hlo''.trans (Nat.le_of_dvd hrpos htr)
    have hprod := Nat.mul_le_mul hlo (Nat.mul_le_mul hlo' hlor)
    rw [hu,hr] at hb
    have hb2 : lo * (lo*lo) ≤ p*(q*r) := hprod
    nlinarith only [hb,hb2]
  have he : x = p*q := by simpa [hr,hr1] using hu
  rcases le_total p q with h | h
  · exact ⟨p,q,hp,hq,hlo,h,he⟩
  · exact ⟨q,p,hq,hp,hlo',h,he.trans (Nat.mul_comm _ _)⟩

theorem prior_older {f g : ℕ → ℕ} {N i : ℕ} (hi : i < N) (h : ∀ j < N, f j = g j) :
    older f N i = older g N i := by
  ext j
  simp only [older,Finset.mem_filter,Finset.mem_range]
  constructor <;> rintro ⟨hj,hji,hs⟩ <;> refine ⟨hj,hji,?_⟩
  · simpa [h j hj,h i hi] using hs
  · simpa [h j hj,h i hi] using hs

set_option maxRecDepth 8192 in
theorem no_small_factors {f : ℕ → ℕ} (hf : Valid f) {n : ℕ} (hn : 20 ≤ n)
    (hpre : ∀ j < n, f j = listed terms j) {p : ℕ} (hp : p.Prime) (hd : p ∣ f n) :
    17 ≤ p := by
  by_contra! hsmall
  have hc : ∀ r : Fin 17, r.val.Prime → ∃ j : Fin 20,
      r.val ∣ listed terms j ∧ (older (listed terms) 20 j).card = j.val := by decide
  obtain ⟨j,hj,hcap⟩ := hc ⟨p,hsmall⟩ hp
  have he : (outside hf 20 j).card = 0 := by
    rw [card_outside,prior_older j.isLt (fun i hi => hpre i (hi.trans_le hn)),hcap,Nat.sub_self]
  have hmem : n ∈ outside hf 20 j := (mem_outside hf).mpr ⟨hn,(j.isLt.trans_le hn).ne',
    (gcd_gt_iff (hf.1 n).1).mpr ⟨p,hp,hd,hpre j (j.isLt.trans_le hn) ▸ hj⟩⟩
  rw [Finset.card_eq_zero.mp he] at hmem
  exact Finset.notMem_empty _ hmem

theorem one_lt_term {f : ℕ → ℕ} (hf : Valid f) {n : ℕ} (hn : 0 < n) : 1 < f n := by
  by_contra! h
  have he : f n = 1 := by have := (hf.1 n).1;omega
  have hzero := card_neighbors hf n
  have hempty : neighbors hf n = ∅ := by ext j; simp [he]
  rw [hempty,Finset.card_empty] at hzero
  omega

theorem outside_subset_union_of_dvd {f : ℕ → ℕ} (hf : Valid f) {N a b c : ℕ}
    (hb : b < N) (hc : c < N) (hdiv : f a ∣ (f b * f c)^9) :
    outside hf N a ⊆ outside hf N b ∪ outside hf N c := by
  intro t ht
  obtain ⟨htN,_,hsh⟩ := (mem_outside hf).mp ht
  obtain ⟨p,hp,hpt,hpa⟩ := (gcd_gt_iff (hf.1 t).1).mp hsh
  rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow (hpa.trans hdiv)) with hb' | hc'
  · exact Finset.mem_union.mpr (.inl ((mem_outside hf).mpr ⟨htN,(hb.trans_le htN).ne',
      (gcd_gt_iff (hf.1 t).1).mpr ⟨p,hp,hpt,hb'⟩⟩))
  · exact Finset.mem_union.mpr (.inr ((mem_outside hf).mpr ⟨htN,(hc.trans_le htN).ne',
      (gcd_gt_iff (hf.1 t).1).mpr ⟨p,hp,hpt,hc'⟩⟩))

theorem rectangle_bound {f : ℕ → ℕ} (hf : Valid f) {N n a b c z : ℕ}
    (hb : b < N) (hc : c < N) (hz : z < N) (h0 : (outside hf N z).card = 0)
    (hab : f a ∣ (f b * f z)^9) (hac : f a ∣ (f c * f z)^9)
    (hn : f n ∣ (f b * f c)^9) :
    (outside hf N a).card + (outside hf N n).card ≤
    (outside hf N b).card + (outside hf N c).card := by
  have hz0 := Finset.card_eq_zero.mp h0
  have h1 := outside_subset_union_of_dvd hf hb hz hab
  have h2 := outside_subset_union_of_dvd hf hc hz hac
  rw [hz0,Finset.union_empty] at h1 h2
  have ha : outside hf N a ⊆ outside hf N b ∩ outside hf N c := fun j hj =>
    Finset.mem_inter.mpr ⟨h1 hj,h2 hj⟩
  have hh := Nat.add_le_add (Finset.card_le_card ha)
    (Finset.card_le_card (outside_subset_union_of_dvd hf hb hc hn))
  have he := Finset.card_union_add_card_inter (outside hf N b) (outside hf N c)
  omega

def BigCover (z : ℕ) : Finset ℕ :=
  ([z % 41,z / 41].filter (fun i => 0 < i)).toFinset.image (fun i => i-1)

def Rectangle (n x a b c z : ℕ) : Prop :=
  a < n ∧ b < n ∧ c < n ∧ z < n ∧ z = stepCount n x z ∧
  listed terms a ∣ (listed terms b * listed terms z)^9 ∧
  listed terms a ∣ (listed terms c * listed terms z)^9 ∧
  x ∣ (listed terms b * listed terms c)^9 ∧
  (b - stepCount n x b) + (c - stepCount n x c) <
    (a - stepCount n x a) + (n - stepCount n x n)

instance (n x a b c z : ℕ) : Decidable (Rectangle n x a b c z) := by
  unfold Rectangle;infer_instance

def rectangleData : Array (ℕ × ℕ × ℕ × ℕ) :=
  #[(7,15,17,4),(7,15,18,4),(7,17,18,4),(11,23,25,5)]

def atStep (n x i : ℕ) : ℕ := if i = n then x else listed terms i

def ShiftCover (n x k : ℕ) : Prop :=
  let a := k % 41
  let T := BigCover (k / 41)
  a ≤ n ∧ (∀ i ∈ T, i ≤ n) ∧ atStep n x a ∣ (∏ i ∈ T, atStep n x i)^9 ∧
     (∑ i ∈ T, (i - stepCount n x i)) < a - stepCount n x a

instance (n x k : ℕ) : Decidable (ShiftCover n x k) := by unfold ShiftCover;infer_instance

def RejectBig (n x code : ℕ) : Prop :=
  if code < 40 then code < n ∧ code < stepCount n x code
  else if code < 2000 then
    let T := BigCover (code-40)
    (∀ i ∈ T, i < n) ∧ x ∣ (∏ i ∈ T, listed terms i)^9 ∧
       (∑ i ∈ T, (i - stepCount n x i)) < n - stepCount n x n
  else if code < 3000 then
    let r := rectangleData[code-2000]?.getD (0,0,0,0)
    Rectangle n x r.1 r.2.1 r.2.2.1 r.2.2.2
  else ShiftCover n x (code-3000)

instance (n x code : ℕ) : Decidable (RejectBig n x code) := by unfold RejectBig;infer_instance

theorem rectangle_sound {f : ℕ → ℕ} (hf : Valid f) {n x a b c z : ℕ} (hn : n < 40)
    (hpre : ∀ j < n, f j = listed terms j) (hx : f n = x) (h : Rectangle n x a b c z) : False := by
  obtain ⟨ha,hb,hc,hz,hdz,hab,hac,hnc,hm⟩ := h
  have hd : ∀ i ≤ n, (outside hf (n+1) i).card = i - stepCount n x i := fun i hi => by
    rw [card_outside,stepCount_eq hn hi hpre hx]
  have h0 : (outside hf (n+1) z).card = 0 := by rw [hd _ hz.le,← hdz,Nat.sub_self]
  have h1 : f a ∣ (f b * f z)^9 := by simpa [hpre a ha,hpre b hb,hpre z hz] using hab
  have h2 : f a ∣ (f c * f z)^9 := by simpa [hpre a ha,hpre c hc,hpre z hz] using hac
  have h3 : f n ∣ (f b * f c)^9 := by simpa [hx,hpre b hb,hpre c hc] using hnc
  have hr := rectangle_bound hf (N := n+1) (by omega : b < n+1) (by omega : c < n+1)
    (by omega : z < n+1) h0 h1 h2 h3
  rw [hd _ ha.le,hd _ le_rfl,hd _ hb.le,hd _ hc.le] at hr
  exact hm.not_ge hr


theorem shifted_sound {n x k : ℕ} (hn : n < 40) (h : ShiftCover n x k) {f : ℕ → ℕ}
    (hf : Valid f) (hpre : ∀ j < n, f j = listed terms j) (hx : f n = x) : False := by
  let a := k % 41
  let T := BigCover (k / 41)
  obtain ⟨ha,hT,hdiv,hsum⟩ := h
  have he : ∀ i ≤ n, f i = atStep n x i := by
    intro i hi
    by_cases h : i = n
    · simpa [atStep,h] using hx
    · simpa [atStep,h] using hpre i (by omega)
  have hcover : ∀ p ∈ (f a).primeFactors, ∃ i ∈ T, p ∣ f i := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hd : p ∣ atStep n x a := he a ha ▸ Nat.dvd_of_mem_primeFactors hp
    obtain ⟨j,hj,hj'⟩ := (hprime.prime.dvd_finsetProd_iff (atStep n x)).mp (hprime.dvd_of_dvd_pow (hd.trans hdiv))
    exact ⟨j,hj,he j (hT j hj) ▸ hj'⟩
  have bound := cover_bound hf (N := n+1) (n := a) T (fun i hi => Nat.lt_succ_of_le (hT i hi)) hcover
  rw [stepCount_eq hn ha hpre hx] at bound
  have hh : ∑ i ∈ T, (i - (older f (n+1) i).card) = ∑ i ∈ T, (i - stepCount n x i) :=
    Finset.sum_congr rfl fun i hi => by rw [stepCount_eq hn (hT i hi) hpre hx]
  rw [hh] at bound
  exact hsum.not_ge bound

theorem rejectBig_sound {n x code : ℕ} (hn : n < 40) (h : RejectBig n x code) {f : ℕ → ℕ}
    (hf : Valid f) (hpre : ∀ j < n, f j = listed terms j) (hx : f n = x) : False := by
  unfold RejectBig at h
  split_ifs at h with hc hc' hc''
  · have hd := older_le hf (n+1) code
    rw [stepCount_eq hn h.1.le hpre hx] at hd
    exact (Nat.not_lt_of_ge hd) h.2
  · let T := BigCover (code-40)
    obtain ⟨hT,hdiv,hsum⟩ := h
    have hcover : ∀ p ∈ (f n).primeFactors, ∃ i ∈ T, p ∣ f i := by
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hd : p ∣ x := hx ▸ Nat.dvd_of_mem_primeFactors hp
      obtain ⟨j,hj,hj'⟩ := (hprime.prime.dvd_finsetProd_iff (listed terms)).mp (hprime.dvd_of_dvd_pow (hd.trans hdiv))
      exact ⟨j,hj,hpre j (hT j hj) ▸ hj'⟩
    have bound := cover_bound hf (N := n+1) (n := n) T (fun i hi => (hT i hi).trans (Nat.lt_succ_self _)) hcover
    rw [stepCount_eq hn le_rfl hpre hx] at bound
    have he : ∑ i ∈ T, (i - (older f (n+1) i).card) = ∑ i ∈ T, (i - stepCount n x i) :=
      Finset.sum_congr rfl fun i hi => by rw [stepCount_eq hn (hT i hi).le hpre hx]
    rw [he] at bound
    exact (Nat.not_lt_of_ge bound) hsum
  · exact rectangle_sound hf hn hpre hx h
  · exact shifted_sound hn h hf hpre hx

def BlockGood (n lo hi : ℕ) : Prop := ∀ x, lo ≤ x → x < hi → ∃ code, Reject n x code

theorem block_of_codes (n lo : ℕ) (codes : Array ℕ)
    (h : ∀ j : Fin codes.size, Reject n (lo+j) codes[j]) : BlockGood n lo (lo+codes.size) := by
  intro x hlo hhi
  let j : Fin codes.size := ⟨x-lo,by omega⟩
  have he : lo + (j:ℕ) = x := by dsimp [j];omega
  exact ⟨codes[j],he ▸ h j⟩

theorem BlockGood.join {n lo mid hi : ℕ} (a : BlockGood n lo mid) (b : BlockGood n mid hi) :
    BlockGood n lo hi := fun x hlo hhi => (lt_or_ge x mid).elim (fun h => a x hlo h) (fun h => b x h hhi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_0_0 : BlockGood 0 0 1 :=
  block_of_codes 0 0 #[0] (by decide)

private theorem lower_0 : BlockGood 0 0 1 :=
  cert_0_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_1_0 : BlockGood 1 0 4 :=
  block_of_codes 1 0 #[0, 21, 0, 0] (by decide)

private theorem lower_1 : BlockGood 1 0 4 :=
  cert_1_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_2_0 : BlockGood 2 0 6 :=
  block_of_codes 2 0 #[0, 21, 0, 0, 23, 0] (by decide)

private theorem lower_2 : BlockGood 2 0 6 :=
  cert_2_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_3_0 : BlockGood 3 0 15 :=
  block_of_codes 3 0 #[0, 21, 0, 0, 2, 0, 2, 0, 2, 24, 2, 0, 2, 0, 2] (by decide)

private theorem lower_3 : BlockGood 3 0 15 :=
  cert_3_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_4_0 : BlockGood 4 0 24 :=
  block_of_codes 4 0 #[0, 21, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_4_24 : BlockGood 4 24 35 :=
  block_of_codes 4 24 #[2, 25, 2, 3, 2, 0, 2, 0, 2, 3, 2] (by decide)

private theorem lower_4 : BlockGood 4 0 35 :=
  (cert_4_0.join cert_4_24)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_5_0 : BlockGood 5 0 24 :=
  block_of_codes 5 0 #[0, 21, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_5_24 : BlockGood 5 24 48 :=
  block_of_codes 5 24 #[2, 25, 2, 3, 2, 0, 2, 0, 2, 3, 2, 26, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_5_48 : BlockGood 5 48 55 :=
  block_of_codes 5 48 #[2, 26, 2, 3, 2, 0, 2] (by decide)

private theorem lower_5 : BlockGood 5 0 55 :=
  (cert_5_0.join (cert_5_24.join cert_5_48))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_6_0 : BlockGood 6 0 24 :=
  block_of_codes 6 0 #[0, 21, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_6_24 : BlockGood 6 24 48 :=
  block_of_codes 6 24 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_6_48 : BlockGood 6 48 72 :=
  block_of_codes 6 48 #[2, 26, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_6_72 : BlockGood 6 72 91 :=
  block_of_codes 6 72 #[2, 0, 2, 3, 2, 152, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2] (by decide)

private theorem lower_6 : BlockGood 6 0 91 :=
  ((cert_6_0.join cert_6_24).join (cert_6_48.join cert_6_72))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_7_0 : BlockGood 7 0 24 :=
  block_of_codes 7 0 #[0, 21, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_7_24 : BlockGood 7 24 48 :=
  block_of_codes 7 24 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_7_48 : BlockGood 7 48 72 :=
  block_of_codes 7 48 #[2, 26, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_7_72 : BlockGood 7 72 96 :=
  block_of_codes 7 72 #[2, 0, 2, 3, 2, 152, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 28, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_7_96 : BlockGood 7 96 119 :=
  block_of_codes 7 96 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2] (by decide)

private theorem lower_7 : BlockGood 7 0 119 :=
  ((cert_7_0.join cert_7_24).join (cert_7_48.join (cert_7_72.join cert_7_96)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_8_0 : BlockGood 8 0 24 :=
  block_of_codes 8 0 #[0, 21, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_8_24 : BlockGood 8 24 48 :=
  block_of_codes 8 24 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_8_48 : BlockGood 8 48 72 :=
  block_of_codes 8 48 #[2, 5, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_8_72 : BlockGood 8 72 96 :=
  block_of_codes 8 72 #[2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 5, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_8_96 : BlockGood 8 96 120 :=
  block_of_codes 8 96 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_8_120 : BlockGood 8 120 144 :=
  block_of_codes 8 120 #[2, 27, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 174] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_8_144 : BlockGood 8 144 168 :=
  block_of_codes 8 144 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_8_168 : BlockGood 8 168 187 :=
  block_of_codes 8 168 #[2, 28, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2] (by decide)

private theorem lower_8 : BlockGood 8 0 187 :=
  (((cert_8_0.join cert_8_24).join (cert_8_48.join cert_8_72)).join ((cert_8_96.join cert_8_120).join (cert_8_144.join cert_8_168)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_9_0 : BlockGood 9 0 24 :=
  block_of_codes 9 0 #[0, 21, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_9_24 : BlockGood 9 24 48 :=
  block_of_codes 9 24 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_9_48 : BlockGood 9 48 72 :=
  block_of_codes 9 48 #[2, 5, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_9_72 : BlockGood 9 72 96 :=
  block_of_codes 9 72 #[2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 5, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_9_96 : BlockGood 9 96 120 :=
  block_of_codes 9 96 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_9_120 : BlockGood 9 120 144 :=
  block_of_codes 9 120 #[2, 27, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 174] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_9_144 : BlockGood 9 144 168 :=
  block_of_codes 9 144 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_9_168 : BlockGood 9 168 192 :=
  block_of_codes 9 168 #[2, 28, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 195, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_9_192 : BlockGood 9 192 209 :=
  block_of_codes 9 192 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 4, 2, 3, 2] (by decide)

private theorem lower_9 : BlockGood 9 0 209 :=
  (((cert_9_0.join cert_9_24).join (cert_9_48.join cert_9_72)).join ((cert_9_96.join cert_9_120).join (cert_9_144.join (cert_9_168.join cert_9_192))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_10_0 : BlockGood 10 0 24 :=
  block_of_codes 10 0 #[0, 21, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_10_24 : BlockGood 10 24 48 :=
  block_of_codes 10 24 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_10_48 : BlockGood 10 48 72 :=
  block_of_codes 10 48 #[2, 5, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_10_72 : BlockGood 10 72 96 :=
  block_of_codes 10 72 #[2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 5, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_10_96 : BlockGood 10 96 120 :=
  block_of_codes 10 96 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_10_120 : BlockGood 10 120 144 :=
  block_of_codes 10 120 #[2, 27, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 174] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_10_144 : BlockGood 10 144 168 :=
  block_of_codes 10 144 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_10_168 : BlockGood 10 168 192 :=
  block_of_codes 10 168 #[2, 28, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 195, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_10_192 : BlockGood 10 192 216 :=
  block_of_codes 10 192 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 4, 2, 3, 2, 31, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_10_216 : BlockGood 10 216 240 :=
  block_of_codes 10 216 #[2, 5, 2, 3, 2, 196, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_10_240 : BlockGood 10 240 247 :=
  block_of_codes 10 240 #[2, 0, 2, 3, 2, 4, 2] (by decide)

private theorem lower_10 : BlockGood 10 0 247 :=
  (((cert_10_0.join cert_10_24).join (cert_10_48.join (cert_10_72.join cert_10_96))).join ((cert_10_120.join (cert_10_144.join cert_10_168)).join (cert_10_192.join (cert_10_216.join cert_10_240))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_11_0 : BlockGood 11 0 24 :=
  block_of_codes 11 0 #[0, 21, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_11_24 : BlockGood 11 24 48 :=
  block_of_codes 11 24 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_11_48 : BlockGood 11 48 72 :=
  block_of_codes 11 48 #[2, 5, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_11_72 : BlockGood 11 72 96 :=
  block_of_codes 11 72 #[2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 5, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_11_96 : BlockGood 11 96 120 :=
  block_of_codes 11 96 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_11_120 : BlockGood 11 120 144 :=
  block_of_codes 11 120 #[2, 27, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 174] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_11_144 : BlockGood 11 144 168 :=
  block_of_codes 11 144 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_11_168 : BlockGood 11 168 192 :=
  block_of_codes 11 168 #[2, 28, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 195, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_11_192 : BlockGood 11 192 216 :=
  block_of_codes 11 192 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 4, 2, 3, 2, 31, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_11_216 : BlockGood 11 216 240 :=
  block_of_codes 11 216 #[2, 5, 2, 3, 2, 196, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_11_240 : BlockGood 11 240 253 :=
  block_of_codes 11 240 #[2, 0, 2, 3, 2, 4, 2, 238, 2, 3, 2, 0, 2] (by decide)

private theorem lower_11 : BlockGood 11 0 253 :=
  (((cert_11_0.join cert_11_24).join (cert_11_48.join (cert_11_72.join cert_11_96))).join ((cert_11_120.join (cert_11_144.join cert_11_168)).join (cert_11_192.join (cert_11_216.join cert_11_240))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_12_0 : BlockGood 12 0 24 :=
  block_of_codes 12 0 #[0, 21, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_12_24 : BlockGood 12 24 48 :=
  block_of_codes 12 24 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_12_48 : BlockGood 12 48 72 :=
  block_of_codes 12 48 #[2, 5, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_12_72 : BlockGood 12 72 96 :=
  block_of_codes 12 72 #[2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 5, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_12_96 : BlockGood 12 96 120 :=
  block_of_codes 12 96 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_12_120 : BlockGood 12 120 144 :=
  block_of_codes 12 120 #[2, 6, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 6] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_12_144 : BlockGood 12 144 168 :=
  block_of_codes 12 144 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_12_168 : BlockGood 12 168 192 :=
  block_of_codes 12 168 #[2, 28, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 6, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_12_192 : BlockGood 12 192 216 :=
  block_of_codes 12 192 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 4, 2, 3, 2, 6, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_12_216 : BlockGood 12 216 240 :=
  block_of_codes 12 216 #[2, 5, 2, 3, 2, 196, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_12_240 : BlockGood 12 240 264 :=
  block_of_codes 12 240 #[2, 0, 2, 3, 2, 4, 2, 238, 2, 3, 2, 0, 2, 6, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_12_264 : BlockGood 12 264 288 :=
  block_of_codes 12 264 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_12_288 : BlockGood 12 288 299 :=
  block_of_codes 12 288 #[2, 29, 2, 3, 2, 0, 2, 4, 2, 3, 2] (by decide)

private theorem lower_12 : BlockGood 12 0 299 :=
  (((cert_12_0.join (cert_12_24.join cert_12_48)).join (cert_12_72.join (cert_12_96.join cert_12_120))).join ((cert_12_144.join (cert_12_168.join cert_12_192)).join ((cert_12_216.join cert_12_240).join (cert_12_264.join cert_12_288))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_13_0 : BlockGood 13 0 24 :=
  block_of_codes 13 0 #[0, 21, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_13_24 : BlockGood 13 24 48 :=
  block_of_codes 13 24 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_13_48 : BlockGood 13 48 72 :=
  block_of_codes 13 48 #[2, 5, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_13_72 : BlockGood 13 72 96 :=
  block_of_codes 13 72 #[2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 5, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_13_96 : BlockGood 13 96 120 :=
  block_of_codes 13 96 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_13_120 : BlockGood 13 120 144 :=
  block_of_codes 13 120 #[2, 6, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 6] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_13_144 : BlockGood 13 144 168 :=
  block_of_codes 13 144 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_13_168 : BlockGood 13 168 192 :=
  block_of_codes 13 168 #[2, 28, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 6, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_13_192 : BlockGood 13 192 216 :=
  block_of_codes 13 192 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 4, 2, 3, 2, 6, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_13_216 : BlockGood 13 216 240 :=
  block_of_codes 13 216 #[2, 5, 2, 3, 2, 196, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_13_240 : BlockGood 13 240 264 :=
  block_of_codes 13 240 #[2, 0, 2, 3, 2, 4, 2, 238, 2, 3, 2, 0, 2, 6, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_13_264 : BlockGood 13 264 288 :=
  block_of_codes 13 264 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_13_288 : BlockGood 13 288 312 :=
  block_of_codes 13 288 #[2, 29, 2, 3, 2, 0, 2, 4, 2, 3, 2, 280, 2, 5, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_13_312 : BlockGood 13 312 336 :=
  block_of_codes 13 312 #[2, 0, 2, 3, 2, 0, 2, 6, 2, 3, 2, 239, 2, 4, 2, 3, 2, 5, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_13_336 : BlockGood 13 336 360 :=
  block_of_codes 13 336 #[2, 0, 2, 3, 2, 6, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_13_360 : BlockGood 13 360 377 :=
  block_of_codes 13 360 #[2, 31, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2] (by decide)

private theorem lower_13 : BlockGood 13 0 377 :=
  ((((cert_13_0.join cert_13_24).join (cert_13_48.join cert_13_72)).join ((cert_13_96.join cert_13_120).join (cert_13_144.join cert_13_168))).join (((cert_13_192.join cert_13_216).join (cert_13_240.join cert_13_264)).join ((cert_13_288.join cert_13_312).join (cert_13_336.join cert_13_360))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_14_0 : BlockGood 14 0 24 :=
  block_of_codes 14 0 #[0, 21, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_14_24 : BlockGood 14 24 48 :=
  block_of_codes 14 24 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_14_48 : BlockGood 14 48 72 :=
  block_of_codes 14 48 #[2, 5, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_14_72 : BlockGood 14 72 96 :=
  block_of_codes 14 72 #[2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 5, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_14_96 : BlockGood 14 96 120 :=
  block_of_codes 14 96 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_14_120 : BlockGood 14 120 144 :=
  block_of_codes 14 120 #[2, 6, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 6] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_14_144 : BlockGood 14 144 168 :=
  block_of_codes 14 144 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_14_168 : BlockGood 14 168 192 :=
  block_of_codes 14 168 #[2, 28, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 6, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_14_192 : BlockGood 14 192 216 :=
  block_of_codes 14 192 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 4, 2, 3, 2, 6, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_14_216 : BlockGood 14 216 240 :=
  block_of_codes 14 216 #[2, 5, 2, 3, 2, 196, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_14_240 : BlockGood 14 240 264 :=
  block_of_codes 14 240 #[2, 0, 2, 3, 2, 4, 2, 238, 2, 3, 2, 0, 2, 6, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_14_264 : BlockGood 14 264 288 :=
  block_of_codes 14 264 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_14_288 : BlockGood 14 288 312 :=
  block_of_codes 14 288 #[2, 29, 2, 3, 2, 0, 2, 4, 2, 3, 2, 280, 2, 5, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_14_312 : BlockGood 14 312 336 :=
  block_of_codes 14 312 #[2, 0, 2, 3, 2, 0, 2, 6, 2, 3, 2, 239, 2, 4, 2, 3, 2, 5, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_14_336 : BlockGood 14 336 360 :=
  block_of_codes 14 336 #[2, 0, 2, 3, 2, 6, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_14_360 : BlockGood 14 360 384 :=
  block_of_codes 14 360 #[2, 31, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 35, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_14_384 : BlockGood 14 384 403 :=
  block_of_codes 14 384 #[2, 4, 2, 3, 2, 0, 2, 281, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2] (by decide)

private theorem lower_14 : BlockGood 14 0 403 :=
  ((((cert_14_0.join cert_14_24).join (cert_14_48.join cert_14_72)).join ((cert_14_96.join cert_14_120).join (cert_14_144.join cert_14_168))).join (((cert_14_192.join cert_14_216).join (cert_14_240.join cert_14_264)).join ((cert_14_288.join cert_14_312).join (cert_14_336.join (cert_14_360.join cert_14_384)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_0 : BlockGood 15 0 24 :=
  block_of_codes 15 0 #[0, 21, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_24 : BlockGood 15 24 48 :=
  block_of_codes 15 24 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_48 : BlockGood 15 48 72 :=
  block_of_codes 15 48 #[2, 5, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_72 : BlockGood 15 72 96 :=
  block_of_codes 15 72 #[2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 5, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_96 : BlockGood 15 96 120 :=
  block_of_codes 15 96 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_120 : BlockGood 15 120 144 :=
  block_of_codes 15 120 #[2, 6, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 6] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_144 : BlockGood 15 144 168 :=
  block_of_codes 15 144 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_168 : BlockGood 15 168 192 :=
  block_of_codes 15 168 #[2, 7, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 6, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_192 : BlockGood 15 192 216 :=
  block_of_codes 15 192 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 4, 2, 3, 2, 6, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_216 : BlockGood 15 216 240 :=
  block_of_codes 15 216 #[2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_240 : BlockGood 15 240 264 :=
  block_of_codes 15 240 #[2, 0, 2, 3, 2, 4, 2, 7, 2, 3, 2, 0, 2, 6, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_264 : BlockGood 15 264 288 :=
  block_of_codes 15 264 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_288 : BlockGood 15 288 312 :=
  block_of_codes 15 288 #[2, 29, 2, 3, 2, 0, 2, 4, 2, 3, 2, 7, 2, 5, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_312 : BlockGood 15 312 336 :=
  block_of_codes 15 312 #[2, 0, 2, 3, 2, 0, 2, 6, 2, 3, 2, 239, 2, 4, 2, 3, 2, 5, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_336 : BlockGood 15 336 360 :=
  block_of_codes 15 336 #[2, 0, 2, 3, 2, 6, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_360 : BlockGood 15 360 384 :=
  block_of_codes 15 360 #[2, 31, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_384 : BlockGood 15 384 408 :=
  block_of_codes 15 384 #[2, 4, 2, 3, 2, 0, 2, 281, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 6] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_408 : BlockGood 15 408 432 :=
  block_of_codes 15 408 #[2, 0, 2, 3, 2, 5, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 5, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_432 : BlockGood 15 432 456 :=
  block_of_codes 15 432 #[2, 0, 2, 3, 2, 283, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 6, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_456 : BlockGood 15 456 480 :=
  block_of_codes 15 456 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 6, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_480 : BlockGood 15 480 504 :=
  block_of_codes 15 480 #[2, 7, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 323, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_15_504 : BlockGood 15 504 527 :=
  block_of_codes 15 504 #[2, 4, 2, 3, 2, 0, 2, 5, 2, 3, 2, 4, 2, 6, 2, 3, 2, 0, 2, 0, 2, 3, 2] (by decide)

private theorem lower_15 : BlockGood 15 0 527 :=
  ((((cert_15_0.join cert_15_24).join (cert_15_48.join (cert_15_72.join cert_15_96))).join ((cert_15_120.join (cert_15_144.join cert_15_168)).join (cert_15_192.join (cert_15_216.join cert_15_240)))).join (((cert_15_264.join cert_15_288).join (cert_15_312.join (cert_15_336.join cert_15_360))).join ((cert_15_384.join (cert_15_408.join cert_15_432)).join (cert_15_456.join (cert_15_480.join cert_15_504)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_0 : BlockGood 16 0 24 :=
  block_of_codes 16 0 #[0, 21, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_24 : BlockGood 16 24 48 :=
  block_of_codes 16 24 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_48 : BlockGood 16 48 72 :=
  block_of_codes 16 48 #[2, 5, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_72 : BlockGood 16 72 96 :=
  block_of_codes 16 72 #[2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 5, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_96 : BlockGood 16 96 120 :=
  block_of_codes 16 96 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_120 : BlockGood 16 120 144 :=
  block_of_codes 16 120 #[2, 6, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 6] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_144 : BlockGood 16 144 168 :=
  block_of_codes 16 144 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_168 : BlockGood 16 168 192 :=
  block_of_codes 16 168 #[2, 7, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 6, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_192 : BlockGood 16 192 216 :=
  block_of_codes 16 192 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 4, 2, 3, 2, 6, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_216 : BlockGood 16 216 240 :=
  block_of_codes 16 216 #[2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_240 : BlockGood 16 240 264 :=
  block_of_codes 16 240 #[2, 0, 2, 3, 2, 4, 2, 7, 2, 3, 2, 0, 2, 6, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_264 : BlockGood 16 264 288 :=
  block_of_codes 16 264 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_288 : BlockGood 16 288 312 :=
  block_of_codes 16 288 #[2, 29, 2, 3, 2, 0, 2, 4, 2, 3, 2, 7, 2, 5, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_312 : BlockGood 16 312 336 :=
  block_of_codes 16 312 #[2, 0, 2, 3, 2, 0, 2, 6, 2, 3, 2, 239, 2, 4, 2, 3, 2, 5, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_336 : BlockGood 16 336 360 :=
  block_of_codes 16 336 #[2, 0, 2, 3, 2, 6, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_360 : BlockGood 16 360 384 :=
  block_of_codes 16 360 #[2, 31, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_384 : BlockGood 16 384 408 :=
  block_of_codes 16 384 #[2, 4, 2, 3, 2, 0, 2, 281, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 6] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_408 : BlockGood 16 408 432 :=
  block_of_codes 16 408 #[2, 0, 2, 3, 2, 5, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 5, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_432 : BlockGood 16 432 456 :=
  block_of_codes 16 432 #[2, 0, 2, 3, 2, 283, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 6, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_456 : BlockGood 16 456 480 :=
  block_of_codes 16 456 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 6, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_480 : BlockGood 16 480 504 :=
  block_of_codes 16 480 #[2, 7, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 323, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_504 : BlockGood 16 504 528 :=
  block_of_codes 16 504 #[2, 4, 2, 3, 2, 0, 2, 5, 2, 3, 2, 4, 2, 6, 2, 3, 2, 0, 2, 0, 2, 3, 2, 344] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_528 : BlockGood 16 528 552 :=
  block_of_codes 16 528 #[2, 33, 2, 3, 2, 7, 2, 4, 2, 3, 2, 5, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 325] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_552 : BlockGood 16 552 576 :=
  block_of_codes 16 552 #[2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_16_576 : BlockGood 16 576 589 :=
  block_of_codes 16 576 #[2, 0, 2, 3, 2, 5, 2, 6, 2, 3, 2, 0, 2] (by decide)

private theorem lower_16 : BlockGood 16 0 589 :=
  ((((cert_16_0.join (cert_16_24.join cert_16_48)).join (cert_16_72.join (cert_16_96.join cert_16_120))).join ((cert_16_144.join (cert_16_168.join cert_16_192)).join (cert_16_216.join (cert_16_240.join cert_16_264)))).join (((cert_16_288.join (cert_16_312.join cert_16_336)).join (cert_16_360.join (cert_16_384.join cert_16_408))).join ((cert_16_432.join (cert_16_456.join cert_16_480)).join ((cert_16_504.join cert_16_528).join (cert_16_552.join cert_16_576)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_0 : BlockGood 17 0 24 :=
  block_of_codes 17 0 #[0, 21, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_24 : BlockGood 17 24 48 :=
  block_of_codes 17 24 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_48 : BlockGood 17 48 72 :=
  block_of_codes 17 48 #[2, 5, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_72 : BlockGood 17 72 96 :=
  block_of_codes 17 72 #[2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 5, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_96 : BlockGood 17 96 120 :=
  block_of_codes 17 96 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_120 : BlockGood 17 120 144 :=
  block_of_codes 17 120 #[2, 6, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 6] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_144 : BlockGood 17 144 168 :=
  block_of_codes 17 144 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_168 : BlockGood 17 168 192 :=
  block_of_codes 17 168 #[2, 7, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 6, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_192 : BlockGood 17 192 216 :=
  block_of_codes 17 192 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 4, 2, 3, 2, 6, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_216 : BlockGood 17 216 240 :=
  block_of_codes 17 216 #[2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_240 : BlockGood 17 240 264 :=
  block_of_codes 17 240 #[2, 0, 2, 3, 2, 4, 2, 7, 2, 3, 2, 0, 2, 6, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_264 : BlockGood 17 264 288 :=
  block_of_codes 17 264 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_288 : BlockGood 17 288 312 :=
  block_of_codes 17 288 #[2, 29, 2, 3, 2, 0, 2, 4, 2, 3, 2, 7, 2, 5, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_312 : BlockGood 17 312 336 :=
  block_of_codes 17 312 #[2, 0, 2, 3, 2, 0, 2, 6, 2, 3, 2, 239, 2, 4, 2, 3, 2, 5, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_336 : BlockGood 17 336 360 :=
  block_of_codes 17 336 #[2, 0, 2, 3, 2, 6, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_360 : BlockGood 17 360 384 :=
  block_of_codes 17 360 #[2, 31, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_384 : BlockGood 17 384 408 :=
  block_of_codes 17 384 #[2, 4, 2, 3, 2, 0, 2, 281, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 6] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_408 : BlockGood 17 408 432 :=
  block_of_codes 17 408 #[2, 0, 2, 3, 2, 5, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 5, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_432 : BlockGood 17 432 456 :=
  block_of_codes 17 432 #[2, 0, 2, 3, 2, 283, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 6, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_456 : BlockGood 17 456 480 :=
  block_of_codes 17 456 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 6, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_480 : BlockGood 17 480 504 :=
  block_of_codes 17 480 #[2, 7, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 323, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_504 : BlockGood 17 504 528 :=
  block_of_codes 17 504 #[2, 4, 2, 3, 2, 0, 2, 5, 2, 3, 2, 4, 2, 6, 2, 3, 2, 0, 2, 0, 2, 3, 2, 344] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_528 : BlockGood 17 528 552 :=
  block_of_codes 17 528 #[2, 33, 2, 3, 2, 7, 2, 4, 2, 3, 2, 5, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 325] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_552 : BlockGood 17 552 576 :=
  block_of_codes 17 552 #[2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_576 : BlockGood 17 576 600 :=
  block_of_codes 17 576 #[2, 0, 2, 3, 2, 5, 2, 6, 2, 3, 2, 0, 2, 346, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_600 : BlockGood 17 600 624 :=
  block_of_codes 17 600 #[2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_17_624 : BlockGood 17 624 629 :=
  block_of_codes 17 624 #[2, 4, 2, 3, 2] (by decide)

private theorem lower_17 : BlockGood 17 0 629 :=
  ((((cert_17_0.join (cert_17_24.join cert_17_48)).join (cert_17_72.join (cert_17_96.join cert_17_120))).join ((cert_17_144.join (cert_17_168.join cert_17_192)).join ((cert_17_216.join cert_17_240).join (cert_17_264.join cert_17_288)))).join (((cert_17_312.join (cert_17_336.join cert_17_360)).join ((cert_17_384.join cert_17_408).join (cert_17_432.join cert_17_456))).join ((cert_17_480.join (cert_17_504.join cert_17_528)).join ((cert_17_552.join cert_17_576).join (cert_17_600.join cert_17_624)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_0 : BlockGood 18 0 24 :=
  block_of_codes 18 0 #[0, 21, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_24 : BlockGood 18 24 48 :=
  block_of_codes 18 24 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_48 : BlockGood 18 48 72 :=
  block_of_codes 18 48 #[2, 5, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_72 : BlockGood 18 72 96 :=
  block_of_codes 18 72 #[2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 5, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_96 : BlockGood 18 96 120 :=
  block_of_codes 18 96 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_120 : BlockGood 18 120 144 :=
  block_of_codes 18 120 #[2, 6, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 6] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_144 : BlockGood 18 144 168 :=
  block_of_codes 18 144 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_168 : BlockGood 18 168 192 :=
  block_of_codes 18 168 #[2, 7, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 6, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_192 : BlockGood 18 192 216 :=
  block_of_codes 18 192 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 4, 2, 3, 2, 6, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_216 : BlockGood 18 216 240 :=
  block_of_codes 18 216 #[2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_240 : BlockGood 18 240 264 :=
  block_of_codes 18 240 #[2, 0, 2, 3, 2, 4, 2, 7, 2, 3, 2, 0, 2, 6, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_264 : BlockGood 18 264 288 :=
  block_of_codes 18 264 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_288 : BlockGood 18 288 312 :=
  block_of_codes 18 288 #[2, 29, 2, 3, 2, 0, 2, 4, 2, 3, 2, 7, 2, 5, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_312 : BlockGood 18 312 336 :=
  block_of_codes 18 312 #[2, 0, 2, 3, 2, 0, 2, 6, 2, 3, 2, 239, 2, 4, 2, 3, 2, 5, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_336 : BlockGood 18 336 360 :=
  block_of_codes 18 336 #[2, 0, 2, 3, 2, 6, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_360 : BlockGood 18 360 384 :=
  block_of_codes 18 360 #[2, 31, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_384 : BlockGood 18 384 408 :=
  block_of_codes 18 384 #[2, 4, 2, 3, 2, 0, 2, 281, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 6] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_408 : BlockGood 18 408 432 :=
  block_of_codes 18 408 #[2, 0, 2, 3, 2, 5, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 5, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_432 : BlockGood 18 432 456 :=
  block_of_codes 18 432 #[2, 0, 2, 3, 2, 283, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 6, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_456 : BlockGood 18 456 480 :=
  block_of_codes 18 456 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 6, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_480 : BlockGood 18 480 504 :=
  block_of_codes 18 480 #[2, 7, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 323, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_504 : BlockGood 18 504 528 :=
  block_of_codes 18 504 #[2, 4, 2, 3, 2, 0, 2, 5, 2, 3, 2, 4, 2, 6, 2, 3, 2, 0, 2, 0, 2, 3, 2, 344] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_528 : BlockGood 18 528 552 :=
  block_of_codes 18 528 #[2, 33, 2, 3, 2, 7, 2, 4, 2, 3, 2, 5, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 325] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_552 : BlockGood 18 552 576 :=
  block_of_codes 18 552 #[2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_576 : BlockGood 18 576 600 :=
  block_of_codes 18 576 #[2, 0, 2, 3, 2, 5, 2, 6, 2, 3, 2, 0, 2, 346, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_600 : BlockGood 18 600 624 :=
  block_of_codes 18 600 #[2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_624 : BlockGood 18 624 648 :=
  block_of_codes 18 624 #[2, 4, 2, 3, 2, 39, 2, 0, 2, 3, 2, 4, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_648 : BlockGood 18 648 672 :=
  block_of_codes 18 648 #[2, 6, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 327, 2, 3, 2, 6] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_672 : BlockGood 18 672 696 :=
  block_of_codes 18 672 #[2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 4, 2, 3, 2, 7, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_18_696 : BlockGood 18 696 697 :=
  block_of_codes 18 696 #[2] (by decide)

private theorem lower_18 : BlockGood 18 0 697 :=
  ((((cert_18_0.join (cert_18_24.join cert_18_48)).join ((cert_18_72.join cert_18_96).join (cert_18_120.join cert_18_144))).join (((cert_18_168.join cert_18_192).join (cert_18_216.join cert_18_240)).join ((cert_18_264.join cert_18_288).join (cert_18_312.join cert_18_336)))).join (((cert_18_360.join (cert_18_384.join cert_18_408)).join ((cert_18_432.join cert_18_456).join (cert_18_480.join cert_18_504))).join (((cert_18_528.join cert_18_552).join (cert_18_576.join cert_18_600)).join ((cert_18_624.join cert_18_648).join (cert_18_672.join cert_18_696)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_0 : BlockGood 19 0 24 :=
  block_of_codes 19 0 #[0, 21, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_24 : BlockGood 19 24 48 :=
  block_of_codes 19 24 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_48 : BlockGood 19 48 72 :=
  block_of_codes 19 48 #[2, 5, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_72 : BlockGood 19 72 96 :=
  block_of_codes 19 72 #[2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 5, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_96 : BlockGood 19 96 120 :=
  block_of_codes 19 96 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_120 : BlockGood 19 120 144 :=
  block_of_codes 19 120 #[2, 6, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 6] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_144 : BlockGood 19 144 168 :=
  block_of_codes 19 144 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_168 : BlockGood 19 168 192 :=
  block_of_codes 19 168 #[2, 7, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 6, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_192 : BlockGood 19 192 216 :=
  block_of_codes 19 192 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 4, 2, 3, 2, 6, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_216 : BlockGood 19 216 240 :=
  block_of_codes 19 216 #[2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_240 : BlockGood 19 240 264 :=
  block_of_codes 19 240 #[2, 0, 2, 3, 2, 4, 2, 7, 2, 3, 2, 0, 2, 6, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_264 : BlockGood 19 264 288 :=
  block_of_codes 19 264 #[2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_288 : BlockGood 19 288 312 :=
  block_of_codes 19 288 #[2, 29, 2, 3, 2, 0, 2, 4, 2, 3, 2, 7, 2, 5, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_312 : BlockGood 19 312 336 :=
  block_of_codes 19 312 #[2, 0, 2, 3, 2, 0, 2, 6, 2, 3, 2, 239, 2, 4, 2, 3, 2, 5, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_336 : BlockGood 19 336 360 :=
  block_of_codes 19 336 #[2, 0, 2, 3, 2, 6, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_360 : BlockGood 19 360 384 :=
  block_of_codes 19 360 #[2, 31, 2, 3, 2, 4, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_384 : BlockGood 19 384 408 :=
  block_of_codes 19 384 #[2, 4, 2, 3, 2, 0, 2, 281, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 6] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_408 : BlockGood 19 408 432 :=
  block_of_codes 19 408 #[2, 0, 2, 3, 2, 5, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 5, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_432 : BlockGood 19 432 456 :=
  block_of_codes 19 432 #[2, 0, 2, 3, 2, 283, 2, 0, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 6, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_456 : BlockGood 19 456 480 :=
  block_of_codes 19 456 #[2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 6, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_480 : BlockGood 19 480 504 :=
  block_of_codes 19 480 #[2, 7, 2, 3, 2, 4, 2, 0, 2, 3, 2, 0, 2, 323, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_504 : BlockGood 19 504 528 :=
  block_of_codes 19 504 #[2, 4, 2, 3, 2, 0, 2, 5, 2, 3, 2, 4, 2, 6, 2, 3, 2, 0, 2, 0, 2, 3, 2, 344] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_528 : BlockGood 19 528 552 :=
  block_of_codes 19 528 #[2, 33, 2, 3, 2, 7, 2, 4, 2, 3, 2, 5, 2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 325] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_552 : BlockGood 19 552 576 :=
  block_of_codes 19 552 #[2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_576 : BlockGood 19 576 600 :=
  block_of_codes 19 576 #[2, 0, 2, 3, 2, 5, 2, 6, 2, 3, 2, 0, 2, 346, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_600 : BlockGood 19 600 624 :=
  block_of_codes 19 600 #[2, 0, 2, 3, 2, 4, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_624 : BlockGood 19 624 648 :=
  block_of_codes 19 624 #[2, 4, 2, 3, 2, 39, 2, 0, 2, 3, 2, 4, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_648 : BlockGood 19 648 672 :=
  block_of_codes 19 648 #[2, 6, 2, 3, 2, 0, 2, 4, 2, 3, 2, 0, 2, 0, 2, 3, 2, 4, 2, 327, 2, 3, 2, 6] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_672 : BlockGood 19 672 696 :=
  block_of_codes 19 672 #[2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 4, 2, 3, 2, 7, 2, 0, 2, 3, 2, 4] (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert_19_696 : BlockGood 19 696 703 :=
  block_of_codes 19 696 #[2, 40, 2, 3, 2, 0, 2] (by decide)

private theorem lower_19 : BlockGood 19 0 703 :=
  ((((cert_19_0.join (cert_19_24.join cert_19_48)).join ((cert_19_72.join cert_19_96).join (cert_19_120.join cert_19_144))).join (((cert_19_168.join cert_19_192).join (cert_19_216.join cert_19_240)).join ((cert_19_264.join cert_19_288).join (cert_19_312.join cert_19_336)))).join (((cert_19_360.join (cert_19_384.join cert_19_408)).join ((cert_19_432.join cert_19_456).join (cert_19_480.join cert_19_504))).join (((cert_19_528.join cert_19_552).join (cert_19_576.join cert_19_600)).join ((cert_19_624.join cert_19_648).join (cert_19_672.join cert_19_696)))))


def smallPrimes : Array ℕ := #[17, 19, 23, 29, 31, 37, 41, 43, 47]

def largePrimes : Array ℕ := #[17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

set_option maxRecDepth 8192 in
theorem smallPrimeList : ∀ p : Fin 50, p.val.Prime → 17 ≤ p.val →
    ∃ i : Fin 9, smallPrimes[i.val]?.getD 0 = p.val := by decide

set_option maxRecDepth 8192 in
theorem largePrimeList : ∀ q : Fin 142, q.val.Prime → 17 ≤ q.val →
    ∃ j : Fin 28, largePrimes[j.val]?.getD 0 = q.val := by decide

def PairGood (n : ℕ) : Prop := ∀ i : Fin 9, ∀ j : Fin 28,
    let p := smallPrimes[i.val]?.getD 0
    let q := largePrimes[j.val]?.getD 0
    p ≤ q → p*q < listed terms n → ∃ code, RejectBig n (p*q) code
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_20_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 779 → RejectBig 20 (17*q) ((#[48, 458, 540, 622, 663, 58, 59, 33687, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_20_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 779 → RejectBig 20 (19*q) ((#[0, 50, 542, 624, 665, 788, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_20_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 779 → RejectBig 20 (23*q) ((#[0, 0, 52, 626, 667, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_20_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 779 → RejectBig 20 (29*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_20_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 779 → RejectBig 20 (31*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_20_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 779 → RejectBig 20 (37*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_20_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 779 → RejectBig 20 (41*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_20_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 779 → RejectBig 20 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_20_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 779 → RejectBig 20 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_20 : PairGood 20 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_20_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_20_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_20_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_20_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_20_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_20_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_20_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_20_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_20_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_21_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 817 → RejectBig 21 (17*q) ((#[48, 458, 540, 622, 663, 58, 59, 33687, 33687, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_21_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 817 → RejectBig 21 (19*q) ((#[0, 50, 542, 624, 665, 788, 829, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_21_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 817 → RejectBig 21 (23*q) ((#[0, 0, 52, 626, 667, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_21_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 817 → RejectBig 21 (29*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_21_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 817 → RejectBig 21 (31*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_21_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 817 → RejectBig 21 (37*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_21_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 817 → RejectBig 21 (41*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_21_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 817 → RejectBig 21 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_21_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 817 → RejectBig 21 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_21 : PairGood 21 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_21_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_21_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_21_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_21_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_21_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_21_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_21_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_21_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_21_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_22_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 893 → RejectBig 22 (17*q) ((#[48, 458, 540, 622, 663, 58, 59, 950, 33687, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_22_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 893 → RejectBig 22 (19*q) ((#[0, 50, 542, 624, 665, 788, 829, 62, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_22_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 893 → RejectBig 22 (23*q) ((#[0, 0, 52, 626, 667, 790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_22_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 893 → RejectBig 22 (29*q) ((#[0, 0, 0, 54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_22_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 893 → RejectBig 22 (31*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_22_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 893 → RejectBig 22 (37*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_22_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 893 → RejectBig 22 (41*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_22_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 893 → RejectBig 22 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_22_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 893 → RejectBig 22 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_22 : PairGood 22 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_22_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_22_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_22_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_22_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_22_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_22_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_22_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_22_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_22_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_23_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 989 → RejectBig 23 (17*q) ((#[48, 9, 540, 622, 663, 58, 59, 950, 991, 33687, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_23_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 989 → RejectBig 23 (19*q) ((#[0, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_23_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 989 → RejectBig 23 (23*q) ((#[0, 0, 52, 626, 667, 790, 831, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_23_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 989 → RejectBig 23 (29*q) ((#[0, 0, 0, 54, 669, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_23_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 989 → RejectBig 23 (31*q) ((#[0, 0, 0, 0, 55, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_23_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 989 → RejectBig 23 (37*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_23_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 989 → RejectBig 23 (41*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_23_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 989 → RejectBig 23 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_23_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 989 → RejectBig 23 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_23 : PairGood 23 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_23_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_23_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_23_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_23_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_23_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_23_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_23_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_23_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_23_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_24_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 1081 → RejectBig 24 (17*q) ((#[48, 9, 540, 622, 663, 58, 59, 950, 991, 33687, 33687, 33687, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_24_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 1081 → RejectBig 24 (19*q) ((#[0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_24_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 1081 → RejectBig 24 (23*q) ((#[0, 0, 52, 626, 667, 790, 831, 954, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_24_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 1081 → RejectBig 24 (29*q) ((#[0, 0, 0, 54, 669, 792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_24_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 1081 → RejectBig 24 (31*q) ((#[0, 0, 0, 0, 55, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_24_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 1081 → RejectBig 24 (37*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_24_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 1081 → RejectBig 24 (41*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_24_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 1081 → RejectBig 24 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_24_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 1081 → RejectBig 24 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_24 : PairGood 24 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_24_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_24_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_24_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_24_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_24_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_24_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_24_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_24_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_24_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_25_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 1219 → RejectBig 25 (17*q) ((#[48, 9, 540, 622, 663, 58, 59, 950, 991, 33687, 33687, 33687, 33687, 33687, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_25_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 1219 → RejectBig 25 (19*q) ((#[0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_25_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 1219 → RejectBig 25 (23*q) ((#[0, 0, 52, 626, 667, 790, 831, 954, 995, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_25_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 1219 → RejectBig 25 (29*q) ((#[0, 0, 0, 54, 669, 792, 833, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_25_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 1219 → RejectBig 25 (31*q) ((#[0, 0, 0, 0, 55, 793, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_25_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 1219 → RejectBig 25 (37*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_25_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 1219 → RejectBig 25 (41*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_25_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 1219 → RejectBig 25 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_25_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 1219 → RejectBig 25 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_25 : PairGood 25 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_25_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_25_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_25_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_25_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_25_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_25_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_25_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_25_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_25_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_26_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 1357 → RejectBig 26 (17*q) ((#[48, 9, 540, 622, 663, 58, 59, 950, 991, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_26_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 1357 → RejectBig 26 (19*q) ((#[0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_26_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 1357 → RejectBig 26 (23*q) ((#[0, 0, 52, 626, 667, 790, 831, 954, 995, 66, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_26_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 1357 → RejectBig 26 (29*q) ((#[0, 0, 0, 54, 669, 792, 833, 956, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_26_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 1357 → RejectBig 26 (31*q) ((#[0, 0, 0, 0, 55, 793, 834, 957, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_26_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 1357 → RejectBig 26 (37*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_26_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 1357 → RejectBig 26 (41*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_26_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 1357 → RejectBig 26 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_26_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 1357 → RejectBig 26 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_26 : PairGood 26 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_26_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_26_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_26_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_26_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_26_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_26_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_26_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_26_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_26_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_27_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 1403 → RejectBig 27 (17*q) ((#[48, 9, 540, 622, 663, 58, 59, 950, 991, 1114, 1155, 33687, 33687, 33687, 33687, 33687, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_27_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 1403 → RejectBig 27 (19*q) ((#[0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_27_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 1403 → RejectBig 27 (23*q) ((#[0, 0, 52, 626, 667, 790, 831, 954, 995, 66, 67, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_27_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 1403 → RejectBig 27 (29*q) ((#[0, 0, 0, 54, 669, 792, 833, 956, 997, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_27_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 1403 → RejectBig 27 (31*q) ((#[0, 0, 0, 0, 55, 793, 834, 957, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_27_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 1403 → RejectBig 27 (37*q) ((#[0, 0, 0, 0, 0, 58, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_27_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 1403 → RejectBig 27 (41*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_27_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 1403 → RejectBig 27 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_27_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 1403 → RejectBig 27 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_27 : PairGood 27 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_27_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_27_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_27_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_27_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_27_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_27_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_27_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_27_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_27_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_28_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 1537 → RejectBig 28 (17*q) ((#[48, 9, 540, 622, 663, 58, 59, 950, 991, 1114, 1155, 1196, 33687, 33687, 33687, 33687, 33687, 33687, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_28_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 1537 → RejectBig 28 (19*q) ((#[0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_28_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 1537 → RejectBig 28 (23*q) ((#[0, 0, 52, 626, 667, 790, 831, 954, 995, 66, 67, 68, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_28_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 1537 → RejectBig 28 (29*q) ((#[0, 0, 0, 54, 669, 792, 833, 956, 997, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_28_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 1537 → RejectBig 28 (31*q) ((#[0, 0, 0, 0, 55, 793, 834, 957, 998, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_28_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 1537 → RejectBig 28 (37*q) ((#[0, 0, 0, 0, 0, 58, 837, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_28_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 1537 → RejectBig 28 (41*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_28_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 1537 → RejectBig 28 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_28_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 1537 → RejectBig 28 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_28 : PairGood 28 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_28_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_28_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_28_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_28_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_28_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_28_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_28_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_28_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_28_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_29_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 1643 → RejectBig 29 (17*q) ((#[48, 9, 540, 622, 663, 58, 59, 950, 991, 1114, 1155, 1196, 33687, 33687, 33687, 33687, 33687, 33687, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_29_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 1643 → RejectBig 29 (19*q) ((#[0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_29_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 1643 → RejectBig 29 (23*q) ((#[0, 0, 52, 626, 667, 790, 831, 954, 995, 66, 67, 68, 47308, 47308, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_29_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 1643 → RejectBig 29 (29*q) ((#[0, 0, 0, 54, 669, 792, 833, 956, 997, 1120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_29_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 1643 → RejectBig 29 (31*q) ((#[0, 0, 0, 0, 55, 793, 834, 957, 998, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_29_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 1643 → RejectBig 29 (37*q) ((#[0, 0, 0, 0, 0, 58, 837, 960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_29_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 1643 → RejectBig 29 (41*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_29_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 1643 → RejectBig 29 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_29_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 1643 → RejectBig 29 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_29 : PairGood 29 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_29_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_29_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_29_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_29_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_29_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_29_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_29_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_29_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_29_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_30_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 1769 → RejectBig 30 (17*q) ((#[48, 9, 540, 622, 663, 58, 59, 950, 991, 1114, 1155, 1196, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_30_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 1769 → RejectBig 30 (19*q) ((#[0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_30_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 1769 → RejectBig 30 (23*q) ((#[0, 0, 52, 626, 667, 790, 831, 954, 995, 66, 67, 68, 47308, 47308, 47308, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_30_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 1769 → RejectBig 30 (29*q) ((#[0, 0, 0, 54, 669, 792, 833, 956, 997, 1120, 1161, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_30_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 1769 → RejectBig 30 (31*q) ((#[0, 0, 0, 0, 55, 793, 834, 957, 998, 1121, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_30_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 1769 → RejectBig 30 (37*q) ((#[0, 0, 0, 0, 0, 58, 837, 960, 1001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_30_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 1769 → RejectBig 30 (41*q) ((#[0, 0, 0, 0, 0, 0, 59, 961, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_30_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 1769 → RejectBig 30 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_30_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 1769 → RejectBig 30 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_30 : PairGood 30 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_30_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_30_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_30_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_30_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_30_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_30_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_30_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_30_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_30_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_31_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 1891 → RejectBig 31 (17*q) ((#[48, 9, 540, 622, 663, 58, 59, 950, 991, 1114, 1155, 1196, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_31_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 1891 → RejectBig 31 (19*q) ((#[0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_31_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 1891 → RejectBig 31 (23*q) ((#[0, 0, 52, 626, 667, 790, 831, 954, 995, 66, 67, 68, 47308, 47308, 47308, 47308, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_31_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 1891 → RejectBig 31 (29*q) ((#[0, 0, 0, 54, 669, 792, 833, 956, 997, 1120, 1161, 1202, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_31_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 1891 → RejectBig 31 (31*q) ((#[0, 0, 0, 0, 55, 793, 834, 957, 998, 1121, 1162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_31_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 1891 → RejectBig 31 (37*q) ((#[0, 0, 0, 0, 0, 58, 837, 960, 1001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_31_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 1891 → RejectBig 31 (41*q) ((#[0, 0, 0, 0, 0, 0, 59, 961, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_31_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 1891 → RejectBig 31 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 62, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_31_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 1891 → RejectBig 31 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_31 : PairGood 31 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_31_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_31_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_31_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_31_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_31_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_31_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_31_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_31_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_31_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_32_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 1943 → RejectBig 32 (17*q) ((#[48, 9, 540, 622, 663, 58, 59, 950, 991, 1114, 1155, 1196, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_32_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 1943 → RejectBig 32 (19*q) ((#[0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_32_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 1943 → RejectBig 32 (23*q) ((#[0, 0, 52, 626, 667, 790, 831, 954, 995, 66, 67, 68, 47308, 47308, 47308, 47308, 47308, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_32_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 1943 → RejectBig 32 (29*q) ((#[0, 0, 0, 54, 669, 792, 833, 956, 997, 1120, 1161, 1202, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_32_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 1943 → RejectBig 32 (31*q) ((#[0, 0, 0, 0, 55, 793, 834, 957, 998, 1121, 1162, 1203, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_32_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 1943 → RejectBig 32 (37*q) ((#[0, 0, 0, 0, 0, 58, 837, 960, 1001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_32_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 1943 → RejectBig 32 (41*q) ((#[0, 0, 0, 0, 0, 0, 59, 961, 1002, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_32_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 1943 → RejectBig 32 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 62, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_32_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 1943 → RejectBig 32 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_32 : PairGood 32 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_32_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_32_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_32_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_32_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_32_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_32_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_32_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_32_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_32_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_33_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 2059 → RejectBig 33 (17*q) ((#[48, 9, 540, 622, 663, 58, 59, 950, 991, 1114, 1155, 1196, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_33_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 2059 → RejectBig 33 (19*q) ((#[0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_33_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 2059 → RejectBig 33 (23*q) ((#[0, 0, 52, 626, 667, 790, 831, 954, 995, 66, 67, 68, 47308, 47308, 47308, 47308, 47308, 47308, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_33_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 2059 → RejectBig 33 (29*q) ((#[0, 0, 0, 54, 669, 792, 833, 956, 997, 1120, 1161, 1202, 73, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_33_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 2059 → RejectBig 33 (31*q) ((#[0, 0, 0, 0, 55, 793, 834, 957, 998, 1121, 1162, 1203, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_33_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 2059 → RejectBig 33 (37*q) ((#[0, 0, 0, 0, 0, 58, 837, 960, 1001, 1124, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_33_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 2059 → RejectBig 33 (41*q) ((#[0, 0, 0, 0, 0, 0, 59, 961, 1002, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_33_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 2059 → RejectBig 33 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 62, 1005, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_33_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 2059 → RejectBig 33 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_33 : PairGood 33 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_33_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_33_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_33_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_33_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_33_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_33_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_33_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_33_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_33_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_34_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 2077 → RejectBig 34 (17*q) ((#[48, 9, 540, 622, 663, 58, 59, 950, 991, 1114, 1155, 1196, 1401, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_34_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 2077 → RejectBig 34 (19*q) ((#[0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_34_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 2077 → RejectBig 34 (23*q) ((#[0, 0, 52, 626, 667, 790, 831, 954, 995, 66, 67, 68, 47308, 47308, 47308, 47308, 47308, 47308, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_34_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 2077 → RejectBig 34 (29*q) ((#[0, 0, 0, 54, 669, 792, 833, 956, 997, 1120, 1161, 1202, 73, 74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_34_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 2077 → RejectBig 34 (31*q) ((#[0, 0, 0, 0, 55, 793, 834, 957, 998, 1121, 1162, 1203, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_34_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 2077 → RejectBig 34 (37*q) ((#[0, 0, 0, 0, 0, 58, 837, 960, 1001, 1124, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_34_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 2077 → RejectBig 34 (41*q) ((#[0, 0, 0, 0, 0, 0, 59, 961, 1002, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_34_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 2077 → RejectBig 34 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 62, 1005, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_34_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 2077 → RejectBig 34 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_34 : PairGood 34 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_34_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_34_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_34_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_34_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_34_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_34_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_34_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_34_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_34_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_35_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 2117 → RejectBig 35 (17*q) ((#[48, 9, 540, 622, 663, 58, 59, 950, 991, 1114, 1155, 1196, 1401, 1442, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_35_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 2117 → RejectBig 35 (19*q) ((#[0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_35_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 2117 → RejectBig 35 (23*q) ((#[0, 0, 52, 626, 667, 790, 831, 954, 995, 66, 67, 68, 47308, 47308, 47308, 47308, 47308, 47308, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_35_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 2117 → RejectBig 35 (29*q) ((#[0, 0, 0, 54, 669, 792, 833, 956, 997, 1120, 1161, 1202, 73, 74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_35_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 2117 → RejectBig 35 (31*q) ((#[0, 0, 0, 0, 55, 793, 834, 957, 998, 1121, 1162, 1203, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_35_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 2117 → RejectBig 35 (37*q) ((#[0, 0, 0, 0, 0, 58, 837, 960, 1001, 1124, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_35_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 2117 → RejectBig 35 (41*q) ((#[0, 0, 0, 0, 0, 0, 59, 961, 1002, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_35_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 2117 → RejectBig 35 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 62, 1005, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_35_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 2117 → RejectBig 35 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_35 : PairGood 35 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_35_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_35_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_35_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_35_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_35_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_35_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_35_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_35_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_35_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_36_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 2201 → RejectBig 36 (17*q) ((#[48, 9, 540, 622, 663, 58, 59, 950, 991, 1114, 1155, 1196, 1401, 1442, 1524, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_36_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 2201 → RejectBig 36 (19*q) ((#[0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_36_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 2201 → RejectBig 36 (23*q) ((#[0, 0, 52, 626, 667, 790, 831, 954, 995, 66, 67, 68, 1405, 47308, 47308, 47308, 47308, 47308, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_36_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 2201 → RejectBig 36 (29*q) ((#[0, 0, 0, 54, 669, 792, 833, 956, 997, 1120, 1161, 1202, 73, 74, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_36_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 2201 → RejectBig 36 (31*q) ((#[0, 0, 0, 0, 55, 793, 834, 957, 998, 1121, 1162, 1203, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_36_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 2201 → RejectBig 36 (37*q) ((#[0, 0, 0, 0, 0, 58, 837, 960, 1001, 1124, 1165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_36_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 2201 → RejectBig 36 (41*q) ((#[0, 0, 0, 0, 0, 0, 59, 961, 1002, 1125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_36_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 2201 → RejectBig 36 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 62, 1005, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_36_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 2201 → RejectBig 36 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_36 : PairGood 36 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_36_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_36_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_36_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_36_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_36_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_36_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_36_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_36_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_36_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_37_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 2263 → RejectBig 37 (17*q) ((#[48, 9, 540, 622, 663, 58, 59, 950, 991, 1114, 1155, 1196, 1401, 1442, 1524, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_37_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 2263 → RejectBig 37 (19*q) ((#[0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_37_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 2263 → RejectBig 37 (23*q) ((#[0, 0, 52, 626, 667, 790, 831, 954, 995, 66, 67, 68, 1405, 1446, 47308, 47308, 47308, 47308, 47308, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_37_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 2263 → RejectBig 37 (29*q) ((#[0, 0, 0, 54, 669, 792, 833, 956, 997, 1120, 1161, 1202, 73, 74, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_37_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 2263 → RejectBig 37 (31*q) ((#[0, 0, 0, 0, 55, 793, 834, 957, 998, 1121, 1162, 1203, 75, 77, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_37_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 2263 → RejectBig 37 (37*q) ((#[0, 0, 0, 0, 0, 58, 837, 960, 1001, 1124, 1165, 1206, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_37_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 2263 → RejectBig 37 (41*q) ((#[0, 0, 0, 0, 0, 0, 59, 961, 1002, 1125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_37_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 2263 → RejectBig 37 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 62, 1005, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_37_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 2263 → RejectBig 37 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_37 : PairGood 37 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_37_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_37_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_37_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_37_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_37_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_37_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_37_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_37_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_37_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_38_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 2291 → RejectBig 38 (17*q) ((#[48, 9, 540, 622, 663, 58, 59, 950, 991, 1114, 1155, 1196, 1401, 1442, 1524, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_38_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 2291 → RejectBig 38 (19*q) ((#[0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_38_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 2291 → RejectBig 38 (23*q) ((#[0, 0, 52, 626, 667, 790, 831, 954, 995, 66, 67, 68, 1405, 1446, 47308, 47308, 47308, 47308, 47308, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_38_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 2291 → RejectBig 38 (29*q) ((#[0, 0, 0, 54, 669, 792, 833, 956, 997, 1120, 1161, 1202, 73, 74, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_38_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 2291 → RejectBig 38 (31*q) ((#[0, 0, 0, 0, 55, 793, 834, 957, 998, 1121, 1162, 1203, 75, 77, 78, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_38_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 2291 → RejectBig 38 (37*q) ((#[0, 0, 0, 0, 0, 58, 837, 960, 1001, 1124, 1165, 1206, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_38_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 2291 → RejectBig 38 (41*q) ((#[0, 0, 0, 0, 0, 0, 59, 961, 1002, 1125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_38_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 2291 → RejectBig 38 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 62, 1005, 1128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_38_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 2291 → RejectBig 38 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_38 : PairGood 38 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_38_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_38_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_38_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_38_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_38_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_38_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_38_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_38_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_38_8 j h1 h2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_39_0 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    17 ≤ q → 17*q < 2407 → RejectBig 39 (17*q) ((#[48, 9, 540, 622, 663, 58, 59, 950, 991, 1114, 1155, 1196, 1401, 1442, 1524, 1647, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687, 33687] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_39_1 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    19 ≤ q → 19*q < 2407 → RejectBig 39 (19*q) ((#[0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_39_2 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    23 ≤ q → 23*q < 2407 → RejectBig 39 (23*q) ((#[0, 0, 52, 626, 667, 790, 831, 954, 995, 66, 67, 68, 1405, 1446, 1528, 47308, 47308, 47308, 47308, 47308, 47308, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_39_3 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    29 ≤ q → 29*q < 2407 → RejectBig 39 (29*q) ((#[0, 0, 0, 54, 669, 792, 833, 956, 997, 1120, 1161, 1202, 73, 74, 76, 79, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_39_4 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    31 ≤ q → 31*q < 2407 → RejectBig 39 (31*q) ((#[0, 0, 0, 0, 55, 793, 834, 957, 998, 1121, 1162, 1203, 75, 1449, 78, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_39_5 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    37 ≤ q → 37*q < 2407 → RejectBig 39 (37*q) ((#[0, 0, 0, 0, 0, 58, 837, 960, 1001, 1124, 1165, 1206, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_39_6 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    41 ≤ q → 41*q < 2407 → RejectBig 39 (41*q) ((#[0, 0, 0, 0, 0, 0, 59, 961, 1002, 1125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_39_7 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    43 ≤ q → 43*q < 2407 → RejectBig 39 (43*q) ((#[0, 0, 0, 0, 0, 0, 0, 62, 1005, 1128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem witness_39_8 : ∀ j : Fin 28,
    let q := largePrimes[j.val]?.getD 0
    47 ≤ q → 47*q < 2407 → RejectBig 39 (47*q) ((#[0, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[j.val]?.getD 0) := by decide

private theorem pairs_39 : PairGood 39 := by
  rintro ⟨i,hi⟩ j
  interval_cases i
  · exact fun h1 h2 => ⟨_,witness_39_0 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_39_1 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_39_2 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_39_3 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_39_4 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_39_5 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_39_6 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_39_7 j h1 h2⟩
  · exact fun h1 h2 => ⟨_,witness_39_8 j h1 h2⟩

theorem early_lower {n : ℕ} (hn : n < 20) : BlockGood n 0 (listed terms n) := by
  interval_cases n
  · exact lower_0
  · exact lower_1
  · exact lower_2
  · exact lower_3
  · exact lower_4
  · exact lower_5
  · exact lower_6
  · exact lower_7
  · exact lower_8
  · exact lower_9
  · exact lower_10
  · exact lower_11
  · exact lower_12
  · exact lower_13
  · exact lower_14
  · exact lower_15
  · exact lower_16
  · exact lower_17
  · exact lower_18
  · exact lower_19

theorem later_pairs {n : ℕ} (hlo : 20 ≤ n) (hhi : n < 40) : PairGood n := by
  interval_cases n
  · exact pairs_20
  · exact pairs_21
  · exact pairs_22
  · exact pairs_23
  · exact pairs_24
  · exact pairs_25
  · exact pairs_26
  · exact pairs_27
  · exact pairs_28
  · exact pairs_29
  · exact pairs_30
  · exact pairs_31
  · exact pairs_32
  · exact pairs_33
  · exact pairs_34
  · exact pairs_35
  · exact pairs_36
  · exact pairs_37
  · exact pairs_38
  · exact pairs_39

set_option maxRecDepth 8192 in
theorem terms_bounded : ∀ i : Fin 40, listed terms i ≤ 2407 := by decide

theorem lower_valid {f : ℕ → ℕ} (hf : Valid f) {n : ℕ} (hn : n < 40)
    (hpre : ∀ j < n, f j = listed terms j) : listed terms n ≤ f n := by
  by_contra! hsmall
  by_cases h : n < 20
  · obtain ⟨c,hc⟩ := early_lower h _ (Nat.zero_le _) hsmall
    exact reject_sound hn hc hf hpre rfl
  · have hs : f n < 2407 := hsmall.trans_le (terms_bounded ⟨n,hn⟩)
    obtain ⟨p,q,hp,hq,hlo,hpq,he⟩ := semiprime_below_cube (one_lt_term hf (by omega : 0 < n))
      (hf.1 n).2 (by omega : f n < 17^3) (fun _ hp hd => no_small_factors hf (by omega) hpre hp hd)
    rw [he] at hs
    have hpb : p < 50 := by nlinarith
    have hqb : q < 142 := by nlinarith
    obtain ⟨i,hi⟩ := smallPrimeList ⟨p,hpb⟩ hp hlo
    obtain ⟨j,hj⟩ := largePrimeList ⟨q,hqb⟩ hq (hlo.trans hpq)
    change smallPrimes[i.val]?.getD 0 = p at hi
    change largePrimes[j.val]?.getD 0 = q at hj
    have pr := later_pairs (show 20 ≤ n by omega) hn i j
    dsimp only at pr
    rw [hi,hj] at pr
    obtain ⟨c,hc⟩ := pr hpq (he ▸ hsmall)
    exact rejectBig_sound hn hc hf hpre he

/-- All forty unconstrained lexicographic minima, checked against an infinite extension. -/
theorem first_forty {a : ℕ → ℕ} (ha : IsLexEarliest a) : ∀ i < 40, a i = listed terms i := by
  obtain ⟨g,hg,hgpre⟩ := initial_extends
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hg' : ∀ j < i, g j = a j := fun j hj =>
      (hgpre j (hj.trans hi)).trans (ih j hj (hj.trans hi)).symm
    have upper := lex_le ha hg hg'
    rw [hgpre i hi] at upper
    apply Nat.le_antisymm upper
    let S : Set ℕ := {v | ∃ f, Valid f ∧ (∀ j, j < i → f j = a j) ∧ f i = v}
    have hne : S.Nonempty := ⟨g i,g,hg,hg',rfl⟩
    have hm := Nat.sInf_mem hne
    rw [← show a i = sInf S from ha i] at hm
    obtain ⟨f,hf,hpre,hx⟩ := hm
    exact hx ▸ lower_valid hf hi (fun j hj => (hpre j hj).trans (ih j hj (hj.trans hi)))

set_option maxRecDepth 8192 in
theorem nonsquares : ∀ j : Fin 40, 1 < j.val → ∀ p : Fin 50,
    listed terms j ≠ p.val^2 := by decide

theorem augmentation {n : ℕ} (hlo : 20 ≤ n) (hhi : n < 40) {a : ℕ → ℕ} {p : ℕ}
    (hmin : ∀ i < n, ∀ w < a i, ¬ Candidate a i w) (hc : Candidate a n (p^2)) :
    ∃ v < p^2, Candidate a n v := by
  obtain ⟨f,hf,hpre,hx⟩ := (candidate_iff a n _).mp hc
  obtain ⟨g,hg,hall⟩ := initial_extends
  have hsame : ∀ i < n, a i = listed terms i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have hfpre : ∀ j < i, f j = listed terms j := fun j hj =>
        (hpre j (hj.trans hi)).trans (ih j hj (hj.trans hi))
      refine Nat.le_antisymm ?_ (hpre i hi ▸ lower_valid hf (hi.trans hhi) hfpre)
      by_contra! hlt
      apply hmin i hi _ hlt
      exact (candidate_iff _ _ _).mpr ⟨g,hg,fun j hj =>
        (hall j (hj.trans (hi.trans hhi))).trans (ih j hj (hj.trans hi)).symm,hall i (hi.trans hhi)⟩
  have hpre' : ∀ i < n, f i = listed terms i := fun i hi => (hpre i hi).trans (hsame i hi)
  have he := lower_valid hf hhi hpre'
  rw [hx] at he
  have hlt : listed terms n < p^2 := by
    apply lt_of_le_of_ne he
    intro eq
    have hub := terms_bounded ⟨n,hhi⟩
    change listed terms n ≤ 2407 at hub
    rw [eq] at hub
    have hp : p < 50 := by nlinarith
    exact nonsquares ⟨n,hhi⟩ (by change 1 < n;omega) ⟨p,hp⟩ eq
  exact ⟨listed terms n,hlt,(candidate_iff _ _ _).mpr ⟨g,hg,
    fun j hj => (hall j (hj.trans hhi)).trans (hsame j hj).symm,hall n hhi⟩⟩

end A395970Forty

/-- Finite augmentation in the range from 20 through 39. -/
theorem OMA.solution : OMA.R_oeis_a395970_R1.H2 := by
  intro n hlo hhi a p _ hmin _ hc
  exact A395970Forty.augmentation hlo hhi hmin hc
