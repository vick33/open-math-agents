import OMAReductions.R_oeis_a395970_R1

/-!
# Finite prefix realization and the first twenty minima of A395970

Given finitely many old seed labels, attach fresh prime factors to the edges
of a forest on the tail. Each old seed keeps its prescribed neighbours.
Each tail vertex has a block of children and, beyond the root cutoff, one
parent. Conversely, finitely many neighbours exhaust the prescribed degrees
of a finite frozen prefix, so truncation gives a finite certificate.

The certificate for 703 at index 19 extends the preceding nineteen values.
For every smaller candidate at every index 0 through 19, either a saturated
vertex would exceed its degree, the candidate is prime or zero, or at most two
earlier vertices cover all its prime factors and have too little residual degree.
The 5,446 numerical exclusions are grouped into small independently checked blocks.

The earlier A395970 desk note first found the 703 upper bound and sketched a
fresh-prime forest for that instance. This proof generalizes the construction
and proves exact lexicographic minimality.
-/

namespace A395970Finite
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

def terms : List ℕ := [1, 4, 6, 15, 35, 55, 91, 119, 187, 209, 247, 253, 299, 377, 403, 527, 589, 629, 697, 703]

def aux : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 29, 29, 29, 1073, 18241, 22591, 22591, 22591, 1517, 1517, 1081621, 1081621, 1081621, 1081621, 1081621, 1081621, 1081621, 1363783]

def seedNumbers (i : ℕ) : ℕ := if i < 20 then listed terms i else (listed aux (i-20))^2

theorem seedNumbers_tail (i : ℕ) (hi : 58 ≤ i) : seedNumbers i = 1 := by
  have ha : aux.length ≤ i-20 := by change 38 ≤ i-20; omega
  simp [seedNumbers,show ¬i<20 by omega,listed_above ha]

theorem square_nonprime (x : ℕ) : ¬ (x^2).Prime := by
  rw [pow_two,Nat.prime_mul_iff]
  rintro (⟨hp,he⟩|⟨hp,he⟩) <;> exact hp.ne_one he

set_option maxRecDepth 8192 in
theorem seedNumbers_ok (i : ℕ) : 0 < seedNumbers i ∧ ¬ (seedNumbers i).Prime := by
  by_cases h : i < 20
  · have h' : ∀ j : Fin 20, 0 < listed terms j ∧ ¬ (listed terms j).Prime := by decide
    simpa [seedNumbers,h] using h' ⟨i,h⟩
  · have h' : ∀ j : Fin 38, 0 < listed aux j := by decide
    have hp : 0 < listed aux (i-20) := by
      by_cases hj : i-20 < 38
      · exact h' ⟨_,hj⟩
      · rw [listed_above (by change 38 ≤ i-20;omega)];decide
    simp only [seedNumbers,if_neg h]
    exact ⟨pow_pos hp _,square_nonprime _⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem initial_seed : Seed (listed terms) 20 58 seedNumbers := by
  have hd : ∀ i : Fin 58, (older seedNumbers (58+2) i).card ≤ i := by decide
  have he : ∀ i : Fin 20, (older seedNumbers (58+2) i).card = i := by decide
  refine ⟨by decide,seedNumbers_tail,seedNumbers_ok,fun i hi => by simp [seedNumbers,hi],?_,?_⟩
  · intro i
    by_cases h : i < 58
    · exact hd ⟨_,h⟩
    · simp [older_empty (seedNumbers_tail i (by omega))]
  · exact fun i hi => he ⟨_,hi⟩

theorem initial_extends : ∃ f, Valid f ∧ ∀ i < 20, f i = listed terms i := seed_extends initial_seed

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
  #[0, 1, 2, 3, 4, 5, 6, 6, 7, 5, 6, 4, 5, 4, 6, 6, 4, 4, 4]]

def storedCount (n i : ℕ) : ℕ := ((oldCounts[n]?).getD #[])[i]?.getD 0

set_option maxRecDepth 8192 in
theorem storedCount_eq : ∀ n i : Fin 20, i < n →
    storedCount n i = (older (listed terms) n i).card := by decide

def lastCount (n x : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j => 1 < (listed terms j).gcd x)).card

def stepCount (n x i : ℕ) : ℕ :=
  if i = n then lastCount n x
  else storedCount n i + (if 1 < x.gcd (listed terms i) then 1 else 0)

theorem stepCount_eq {f : ℕ → ℕ} {n x i : ℕ} (hn : n < 20) (hi : i ≤ n)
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

theorem reject_sound {n x code : ℕ} (hn : n < 20) (h : Reject n x code) {f : ℕ → ℕ}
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


theorem all_lower {n : ℕ} (hn : n < 20) : BlockGood n 0 (listed terms n) := by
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

/-- The first twenty terms of the unrestricted sequence. In particular index 19 is 703. -/
theorem first_twenty {a : ℕ → ℕ} (ha : IsLexEarliest a) : ∀ i < 20, a i = listed terms i := by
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
    by_contra! hlt
    let S : Set ℕ := {v | ∃ f, Valid f ∧ (∀ j, j < i → f j = a j) ∧ f i = v}
    have hne : S.Nonempty := ⟨g i,g,hg,hg',rfl⟩
    have hm := Nat.sInf_mem hne
    rw [← show a i = sInf S from ha i] at hm
    obtain ⟨f,hf,hpre,hx⟩ := hm
    obtain ⟨code,hcode⟩ := all_lower hi _ (Nat.zero_le _) hlt
    exact reject_sound hi hcode hf (fun j hj => (hpre j hj).trans (ih j hj (hj.trans hi))) hx

/-- The OEIS listing has 731 at this index. -/
theorem term_nineteen {a : ℕ → ℕ} (ha : IsLexEarliest a) : a 19 = 703 := first_twenty ha 19 (by decide)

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

/-- The lexicographic recursion always defines a sequence. -/
noncomputable def earliest (n : ℕ) : ℕ := sInf {v : ℕ | ∃ f, Valid f ∧
    (∀ i, (h : i < n) → f i = earliest i) ∧ f n = v}
termination_by n

theorem earliest_spec : IsLexEarliest earliest := by
  intro n
  rw [earliest]

theorem every_prefix_extends {a : ℕ → ℕ} (ha : IsLexEarliest a) : ∀ n,
    ∃ f, Valid f ∧ ∀ i < n, f i = a i := by
  intro n
  induction n with
  | zero =>
    obtain ⟨f,hf,_⟩ := initial_extends
    exact ⟨f,hf,by simp⟩
  | succ n ih =>
    obtain ⟨g,hg,hpre⟩ := ih
    let S : Set ℕ := {v | ∃ f, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = v}
    have hne : S.Nonempty := ⟨g n,g,hg,hpre,rfl⟩
    have hm := Nat.sInf_mem hne
    rw [← show a n = sInf S from ha n] at hm
    obtain ⟨f,hf,hpre,hx⟩ := hm
    exact ⟨f,hf,fun i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (hpre i) (fun he => he ▸ hx)⟩


end A395970Finite

/-- Finite realization of every possible next value and the exact first twenty choices. -/
theorem OMA.solution : OMA.R_oeis_a395970_R1.H1 := by
  intro a ha
  exact ⟨A395970Finite.first_twenty ha,A395970Finite.candidate_iff a⟩
