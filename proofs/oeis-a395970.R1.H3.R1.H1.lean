import OMAReductions.R_oeis_a395970_R1_H3_R1

/-!
# Finite decision and dominant-prime augmentation for A395970

Each old prime is represented by its finite set of future slots. The union of
the carriers of the factors of each frozen term has exactly the remaining
degree. Conversely, assign to each slot the product of its old primes and fill
the other degrees with a fresh-prime forest. Relabelling the slots shows that
at most n(n−1)/2 are needed for a prefix of length n. This gives an explicit
finite decision procedure for arbitrary prefixes.

If an old q-carrier requires more slots than the total partner capacity, some
q slot carries none of those partners. Remove q from that slot and introduce
the next term qp. Every old q-carrier exchanges one future neighbour for that
term. The fresh p receives enough slots to realize degree n. Separately,
appending a completely fresh square is always possible. Bertrand's postulate
therefore bounds the next candidate by four times the square of the maximum
of the previous terms and one. The total finite-search recursion is the unique
lexicographically earliest sequence.

The final example forces 17² immediately after the extendible but nongreedy
prefix 1,4,15,91,429,770. Thus a universal assertion for unrestricted prefixes
would fail. The earlier desk note on A395970 introduced the fresh-prime forest
in one particular construction.
-/

namespace A395970Carriers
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
theorem prior_older {f g : ℕ → ℕ} {N i : ℕ} (hi : i < N) (h : ∀ j < N, f j = g j) :
    older f N i = older g N i := by
  ext j
  simp only [older,Finset.mem_filter,Finset.mem_range]
  constructor <;> rintro ⟨hj,hji,hs⟩ <;> refine ⟨hj,hji,?_⟩
  · simpa [h j hj,h i hi] using hs
  · simpa [h j hj,h i hi] using hs


/-- Each old prime owns a finite set of abstract future slots. The slots meeting x are exactly
the union of the carriers of its prime factors. -/
def incidence (m : ℕ → Finset ℕ) (x : ℕ) : Finset ℕ := x.primeFactors.biUnion m

def profile (a : ℕ → ℕ) (N : ℕ) (m : ℕ → Finset ℕ) : Prop :=
  ∀ i < N, (older a N i).card + (incidence m (a i)).card = i

theorem profile_of_valid {a f : ℕ → ℕ} {N : ℕ} (hf : Valid f) (hpre : ∀ i < N, f i = a i) :
    ∃ m, profile a N m := by
  obtain ⟨B,hNB,hB⟩ := neighbors_bounded hf N
  let m := fun p => (Finset.range B).filter (fun j => N ≤ j ∧ p ∣ f j)
  refine ⟨m,?_⟩
  intro i hi
  rw [← hpre i hi,← prior_older hi hpre]
  have hdis : Disjoint (older f N i) (incidence m (f i)) := by
    refine Finset.disjoint_left.mpr fun j ho hm => ?_
    have hj := Finset.mem_range.mp (Finset.mem_filter.mp ho).1
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hm
    exact hj.not_ge (Finset.mem_filter.mp hp).2.1
  have he : neighbors hf i = older f N i ∪ incidence m (f i) := by
    ext j
    rw [mem_neighbors,Finset.mem_union]
    constructor
    · rintro ⟨hne,hg⟩
      by_cases hj : j<N
      · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hne,hg⟩)
      · obtain ⟨p,hp,hpj,hpi⟩ := (gcd_gt_iff (hf.1 j).1).mp hg
        have hJB := hB i hi j ⟨hne,hg⟩
        exact .inr (Finset.mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpi,(hf.1 i).1.ne'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hJB,by omega,hpj⟩⟩)
    · rintro (ho|hm)
      · exact (Finset.mem_filter.mp ho).2
      · obtain ⟨p,hpx,hpj⟩ := Finset.mem_biUnion.mp hm
        have hh := (Finset.mem_filter.mp hpj).2
        exact ⟨(hi.trans_le hh.1).ne',(gcd_gt_iff (hf.1 j).1).mpr
          ⟨p,Nat.prime_of_mem_primeFactors hpx,hh.2,Nat.dvd_of_mem_primeFactors hpx⟩⟩
  rw [← Finset.card_union_of_disjoint hdis,← he,card_neighbors]

def primeUniverse (a : ℕ → ℕ) (N : ℕ) := (Finset.range N).biUnion fun i => (a i).primeFactors

def maskStamp (P : Finset ℕ) (m : ℕ → Finset ℕ) (j : ℕ) : ℕ :=
  ∏ p ∈ P.filter (fun p => j ∈ m p), p

theorem universe_prime {a : ℕ → ℕ} {N p : ℕ} (hp : p ∈ primeUniverse a N) : p.Prime := by
  obtain ⟨_,_,hm⟩ := Finset.mem_biUnion.mp hp
  exact Nat.prime_of_mem_primeFactors hm

theorem stamp_pos (a : ℕ → ℕ) (N : ℕ) (m : ℕ → Finset ℕ) (j : ℕ) :
    0 < maskStamp (primeUniverse a N) m j :=
  Finset.prod_pos fun _ hp => (universe_prime (Finset.mem_filter.mp hp).1).pos

theorem stamp_dvd {a : ℕ → ℕ} {N p j : ℕ} {m : ℕ → Finset ℕ} (hp : p ∈ primeUniverse a N) :
    p ∣ (maskStamp (primeUniverse a N) m j)^2 ↔ j ∈ m p := by
  have hpr := universe_prime hp
  constructor
  · intro h
    obtain ⟨q,hq,hd⟩ := (hpr.prime.dvd_finsetProd_iff id).mp (hpr.dvd_of_dvd_pow h)
    have hq' := Finset.mem_filter.mp hq
    have he : p=q := (Nat.prime_dvd_prime_iff_eq hpr (universe_prime hq'.1)).mp hd
    exact he ▸ hq'.2
  · intro hj
    exact (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hp,hj⟩)).trans
      (dvd_pow_self _ (by decide : 2≠0))

theorem stamp_shared {a : ℕ → ℕ} {N i j : ℕ} (hi : i < N) (ha : 0 < a i)
    (m : ℕ → Finset ℕ) : 1 < ((maskStamp (primeUniverse a N) m j)^2).gcd (a i) ↔
      j ∈ incidence m (a i) := by
  rw [gcd_gt_iff (pow_pos (stamp_pos a N m j) _)]
  constructor
  · rintro ⟨p,hp,hd,hx⟩
    have hpx := Nat.mem_primeFactors.mpr ⟨hp,hx,ha.ne'⟩
    have hm : p ∈ primeUniverse a N := Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,hpx⟩
    exact Finset.mem_biUnion.mpr ⟨p,hpx,(stamp_dvd hm).mp hd⟩
  · intro h
    obtain ⟨p,hpx,hj⟩ := Finset.mem_biUnion.mp h
    have hm : p ∈ primeUniverse a N := Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,hpx⟩
    exact ⟨p,Nat.prime_of_mem_primeFactors hpx,(stamp_dvd hm).mpr hj,Nat.dvd_of_mem_primeFactors hpx⟩

/-- Any finite assignment of abstract slots that meets the frozen degrees is realizable. -/
theorem valid_of_profile {a : ℕ → ℕ} {N : ℕ} (ha : ∀ i < N, 0 < a i ∧ ¬ (a i).Prime)
    {m : ℕ → Finset ℕ} (hm : profile a N m) :
    ∃ f, Valid f ∧ ∀ i < N, f i = a i := by
  let P := primeUniverse a N
  let slots := P.biUnion m
  let M := slots.sup id + 1
  let K := N+M
  let B := K+M
  let shift : ℕ ↪ ℕ := ⟨fun j => K+j,fun _ _ h => Nat.add_left_cancel h⟩
  let b := fun i => if i < N then a i else if K ≤ i ∧ i < B then (maskStamp P m (i-K))^2 else 1
  have hNK : N ≤ K := Nat.le_add_right _ _
  have hKB : K ≤ B := Nat.le_add_right _ _
  have hpre : ∀ i < N, b i = a i := fun i hi => if_pos hi
  have ht : ∀ i ≥ B, b i = 1 := by
    intro i hi
    simp [b,show ¬i<N by omega,show ¬i<B by omega]
  have hstamp : ∀ j < M, b (K+j) = (maskStamp P m j)^2 := by
    intro j hj
    have h : K+j < B := by dsimp [B];omega
    simp [b,show ¬K+j<N by omega,h]
  have hnormal : ∀ i, N ≤ i → ¬ (K ≤ i ∧ i < B) → b i = 1 := by
    intro i hi hn
    simp [b,show ¬i<N by omega,hn]
  have hpos : ∀ i, 0 < b i ∧ ¬ (b i).Prime := by
    intro i
    by_cases h : i<N
    · exact hpre i h ▸ ha i h
    · by_cases hi : K ≤ i ∧ i<B
      · have he : b i = (maskStamp P m (i-K))^2 := by simp [b,h,hi]
        rw [he]
        refine ⟨pow_pos (stamp_pos a N m _) _,?_⟩
        rw [pow_two,Nat.prime_mul_iff]
        rintro (⟨hp,he⟩|⟨hp,he⟩) <;> exact hp.ne_one he
      · simp [hnormal i (by omega) hi,Nat.not_prime_one]
  have hbelow : ∀ i < N, ∀ t ∈ incidence m (a i), t < M := by
    intro i hi t h
    obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp h
    have hpP : p∈P := Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,hp⟩
    have hts : t∈slots := Finset.mem_biUnion.mpr ⟨p,hpP,ht⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f:=id) hts)
  have heq : ∀ i < N, (older b (B+2) i).card = i := by
    intro i hi
    have he : older b (B+2) i = older a N i ∪ (incidence m (a i)).map shift := by
      ext t
      simp only [older,Finset.mem_filter,Finset.mem_range,Finset.mem_union,Finset.mem_map]
      constructor
      · rintro ⟨_,hne,hs⟩
        by_cases ht : t<N
        · exact .inl ⟨ht,hne,by simpa [hpre t ht,hpre i hi] using hs⟩
        · have hb : K ≤ t ∧ t<B := by
            by_contra hb
            simp [hnormal t (by omega) hb] at hs
          have hM : t-K<M := by dsimp [B] at hb;omega
          have htK : K+(t-K)=t := by omega
          have hh := hstamp (t-K) hM
          rw [htK] at hh
          have hs' : 1 < ((maskStamp P m (t-K))^2).gcd (a i) := by simpa [hh,hpre i hi] using hs
          exact .inr ⟨t-K,(stamp_shared hi (ha i hi).1 m).mp hs',htK⟩
      · rintro (⟨ht,hne,hs⟩|⟨j,hj,rfl⟩)
        · exact ⟨by omega,hne,by simpa [hpre t ht,hpre i hi] using hs⟩
        · change K+j < B+2 ∧ K+j ≠ i ∧ 1 < (b (K+j)).gcd (b i)
          have hjM := hbelow i hi j hj
          refine ⟨by dsimp [B];omega,by omega,?_⟩
          rw [hstamp j hjM,hpre i hi]
          exact (stamp_shared hi (ha i hi).1 m).mpr hj
    have hd : Disjoint (older a N i) ((incidence m (a i)).map shift) := by
      refine Finset.disjoint_left.mpr fun t ho ht => ?_
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp ht
      have hh := Finset.mem_range.mp (Finset.mem_filter.mp ho).1
      change K+j<N at hh
      omega
    rw [he,Finset.card_union_of_disjoint hd,Finset.card_map,hm i hi]
  apply seed_extends (N:=N) (B:=B) (b:=b)
  refine ⟨hNK.trans hKB,ht,hpos,hpre,?_,heq⟩
  intro i
  by_cases hi : i<N
  · exact (heq i hi).le
  by_cases hg : K ≤ i ∧ i<B
  · have hsub : older b (B+2) i ⊆ Finset.range N ∪ (Finset.range M).map shift := by
      intro t ht
      by_cases h : t<N
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
      · have hb : K ≤ t ∧ t<B := by
          by_contra hb
          have hs := (Finset.mem_filter.mp ht).2.2
          simp [hnormal t (by omega) hb] at hs
        have hM : t-K<M := by dsimp [B] at hb;omega
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨t-K,Finset.mem_range.mpr hM,
          by change K+(t-K)=t;omega⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simp only [Finset.card_range,Finset.card_map] at hle
    exact hle.trans hg.1
  · simp [older_empty (hnormal i (by omega) hg)]

theorem profile_iff {a : ℕ → ℕ} {N : ℕ} (ha : ∀ i < N, 0 < a i ∧ ¬ (a i).Prime) :
    (∃ f, Valid f ∧ ∀ i < N, f i = a i) ↔ ∃ m, profile a N m :=
  ⟨fun ⟨_,hf,hpre⟩ => profile_of_valid hf hpre,fun ⟨_,hm⟩ => valid_of_profile ha hm⟩

/-- The sum of the frozen degree demands bounds how many distinct future slots are needed. -/
def slotBound (N : ℕ) := ∑ i ∈ Finset.range N, i

theorem slot_count_le {a : ℕ → ℕ} {N : ℕ} {m : ℕ → Finset ℕ} (hm : profile a N m) :
    ((primeUniverse a N).biUnion m).card ≤ slotBound N := by
  have he : (primeUniverse a N).biUnion m = (Finset.range N).biUnion (fun i => incidence m (a i)) := by
    ext t
    simp [primeUniverse,incidence,Finset.mem_biUnion]
    aesop
  rw [he]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i hi => ?_))
  have := hm i (Finset.mem_range.mp hi)
  omega

def fromBounded {a : ℕ → ℕ} {N : ℕ}
    (g : (primeUniverse a N) → Finset (Fin (slotBound N))) (p : ℕ) : Finset ℕ :=
  if hp : p ∈ primeUniverse a N then (g ⟨p,hp⟩).map Fin.valEmbedding else ∅

/-- An explicitly finite feasibility problem. A choice assigns a subset of the bounded slot
indices to each of the finitely many old prime factors. -/
def BoundedProfile (a : ℕ → ℕ) (N : ℕ) : Prop :=
  ∃ g : (primeUniverse a N) → Finset (Fin (slotBound N)), ∀ i : Fin N,
    (older a N i).card + (incidence (fromBounded g) (a i)).card = i

instance (a : ℕ → ℕ) (N : ℕ) : Decidable (BoundedProfile a N) := by
  unfold BoundedProfile
  infer_instance

theorem compress_profile {a : ℕ → ℕ} {N : ℕ} {m : ℕ → Finset ℕ} (hm : profile a N m) :
    BoundedProfile a N := by
  classical
  let P := primeUniverse a N
  let U := P.biUnion m
  let iso : U ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let code := fun t => if ht : t∈U then (iso ⟨t,ht⟩).val else U.card+t
  have hsmall : ∀ t ∈ U, code t < U.card := by
    intro t ht
    simp [code,ht]
  have hlarge : ∀ t ∉ U, U.card ≤ code t := by
    intro t ht
    simp [code,ht]
  have hinj : Function.Injective code := by
    intro x y he
    by_cases hx : x∈U <;> by_cases hy : y∈U
    · have hxy : iso ⟨x,hx⟩ = iso ⟨y,hy⟩ := Fin.ext (by simpa [code,hx,hy] using he)
      exact congrArg Subtype.val (iso.injective hxy)
    · exact ((hsmall x hx).not_ge (he ▸ hlarge y hy)).elim
    · exact ((hsmall y hy).not_ge (he ▸ hlarge x hx)).elim
    · simpa [code,hx,hy] using he
  let e : ℕ ↪ ℕ := ⟨code,hinj⟩
  have hbound (p : P) : ∀ t ∈ (m p).map e, t < slotBound N := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp ht
    exact (hsmall j (Finset.mem_biUnion.mpr ⟨p,p.property,hj⟩)).trans_le (slot_count_le hm)
  let g : P → Finset (Fin (slotBound N)) := fun p => ((m p).map e).attachFin (hbound p)
  refine ⟨g,?_⟩
  intro i
  have hg (p : ℕ) (hp : p ∈ P) : fromBounded g p = (m p).map e := by
    simp [fromBounded,show p ∈ primeUniverse a N from hp,g,Finset.map_valEmbedding_attachFin]
  have he : incidence (fromBounded g) (a i) = (incidence m (a i)).map e := by
    ext t
    constructor
    · intro ht
      obtain ⟨p,hp,hpt⟩ := Finset.mem_biUnion.mp ht
      have hpP : p∈P := Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr i.isLt,hp⟩
      rw [hg p hpP] at hpt
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hpt
      exact Finset.mem_map.mpr ⟨j,Finset.mem_biUnion.mpr ⟨p,hp,hj⟩,rfl⟩
    · intro ht
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp ht
      obtain ⟨p,hp,hpj⟩ := Finset.mem_biUnion.mp hj
      have hpP : p∈P := Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr i.isLt,hp⟩
      exact Finset.mem_biUnion.mpr ⟨p,hp,hg p hpP ▸ Finset.mem_map.mpr ⟨j,hpj,rfl⟩⟩
  rw [he,Finset.card_map]
  exact hm i i.isLt

def prefixDecision (a : ℕ → ℕ) (N : ℕ) : Bool :=
  decide ((∀ i : Fin N, 0 < a i ∧ ¬ (a i).Prime) ∧ BoundedProfile a N)

theorem prefixDecision_spec (a : ℕ → ℕ) (N : ℕ) :
    prefixDecision a N = true ↔ ∃ f, Valid f ∧ ∀ i < N, f i = a i := by
  rw [prefixDecision,decide_eq_true_eq]
  constructor
  · rintro ⟨hpos,g,hg⟩
    exact valid_of_profile (fun i hi => hpos ⟨i,hi⟩) (m:=fromBounded g) (fun i hi => hg ⟨i,hi⟩)
  · rintro ⟨f,hf,hpre⟩
    obtain ⟨m,hm⟩ := profile_of_valid hf hpre
    exact ⟨fun i => hpre i i.isLt ▸ hf.1 i,compress_profile hm⟩

def owners (a : ℕ → ℕ) (N q : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun i => q ∈ (a i).primeFactors

def partners (a : ℕ → ℕ) (N q : ℕ) : Finset ℕ :=
  ((owners a N q).biUnion fun i => (a i).primeFactors).erase q

def deficit (a : ℕ → ℕ) (N i : ℕ) : ℕ := i - (older a N i).card

/-- At one owner of q, the remaining degree exceeds the sum of certified upper bounds for
the future counts of all primes that co-occur with q in the frozen prefix. -/
def Dominates (a : ℕ → ℕ) (N q : ℕ) : Prop :=
  ∃ i ∈ owners a N q, ∃ cap : ℕ → ℕ,
    (∀ r ∈ partners a N q, ∃ j < N, r ∈ (a j).primeFactors ∧ deficit a N j ≤ cap r) ∧
    ∑ r ∈ partners a N q, cap r < deficit a N i

theorem profile_deficit {a : ℕ → ℕ} {N : ℕ} {m : ℕ → Finset ℕ} (hm : profile a N m)
    {i : ℕ} (hi : i < N) : (incidence m (a i)).card = deficit a N i := by
  have := hm i hi
  unfold deficit
  omega

theorem owner_prime {a : ℕ → ℕ} {N q i : ℕ} (hi : i ∈ owners a N q) : q.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hi).2

theorem partner_mem {a : ℕ → ℕ} {N q i r : ℕ} (hi : i ∈ owners a N q)
    (hr : r ∈ (a i).primeFactors) (hne : r ≠ q) : r ∈ partners a N q :=
  Finset.mem_erase.mpr ⟨hne,Finset.mem_biUnion.mpr ⟨i,hi,hr⟩⟩

theorem dominance_slot {a : ℕ → ℕ} {N q : ℕ} {m : ℕ → Finset ℕ} (hm : profile a N m)
    (hdom : Dominates a N q) :
    ∃ t ∈ m q, ∀ i ∈ owners a N q, ∀ r ∈ (a i).primeFactors, r ≠ q → t ∉ m r := by
  obtain ⟨i,hi,cap,hub,hgap⟩ := hdom
  have hiN := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  let R := partners a N q
  have hlim : ∀ r ∈ R, (m r).card ≤ cap r := by
    intro r hr
    obtain ⟨j,hj,hpr,hcap⟩ := hub r hr
    have hs : m r ⊆ incidence m (a j) := fun t ht => Finset.mem_biUnion.mpr ⟨r,hpr,ht⟩
    exact (Finset.card_le_card hs).trans ((profile_deficit hm hj).le.trans hcap)
  have hlo : (R.biUnion m).card < (incidence m (a i)).card := by
    rw [profile_deficit hm hiN]
    exact lt_of_le_of_lt (Finset.card_biUnion_le.trans (Finset.sum_le_sum hlim)) hgap
  have hnot : ¬ incidence m (a i) ⊆ R.biUnion m := fun hs => hlo.not_ge (Finset.card_le_card hs)
  obtain ⟨t,ht,hnone⟩ := Finset.not_subset.mp hnot
  obtain ⟨p,hp,hpt⟩ := Finset.mem_biUnion.mp ht
  have hpq : p=q := by
    by_contra hne
    exact hnone (Finset.mem_biUnion.mpr ⟨p,partner_mem hi hp hne,hpt⟩)
  refine ⟨t,hpq ▸ hpt,?_⟩
  intro j hj r hr hne ht
  exact hnone (Finset.mem_biUnion.mpr ⟨r,partner_mem hj hr hne,ht⟩)

theorem biUnion_erase_separable (s : Finset ℕ) (f : ℕ → Finset ℕ) {q t : ℕ}
    (hq : q ∈ s) (ht : t ∈ f q) (hsep : ∀ r ∈ s, r ≠ q → t ∉ f r) :
    s.biUnion (fun r => if r = q then (f r).erase t else f r) = (s.biUnion f).erase t := by
  classical
  aesop

theorem shared_product_fresh {q p x : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hpx : ¬ p ∣ x) : 1 < (q*p).gcd x ↔ q ∣ x := by
  rw [gcd_gt_iff (Nat.mul_pos hq.pos hp.pos)]
  constructor
  · rintro ⟨r,hr,hd,hrx⟩
    rcases hr.dvd_mul.mp hd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hr hq).mp h ▸ hrx
    · exact (hpx ((Nat.prime_dvd_prime_iff_eq hr hp).mp h ▸ hrx)).elim
  · intro h
    exact ⟨q,hq,dvd_mul_right _ _,h⟩

theorem owner_capacity {a : ℕ → ℕ} {N q i t : ℕ} {m : ℕ → Finset ℕ}
    (ha : ∀ j < N, 0 < a j) (hm : profile a N m) (hi : i ∈ owners a N q) (ht : t ∈ m q) :
    (owners a N q).card + ((m q).erase t).card ≤ i := by
  let C := owners a N q
  have hiN := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hqi := (Finset.mem_filter.mp hi).2
  have hsub : C.erase i ⊆ older a N i := by
    intro j hj
    obtain ⟨hji,ho⟩ := Finset.mem_erase.mp hj
    obtain ⟨hjN,hqj⟩ := Finset.mem_filter.mp ho
    exact Finset.mem_filter.mpr ⟨hjN,hji,(gcd_gt_iff (ha j (Finset.mem_range.mp hjN))).mpr
      ⟨q,owner_prime hi,Nat.dvd_of_mem_primeFactors hqj,Nat.dvd_of_mem_primeFactors hqi⟩⟩
  have hs : m q ⊆ incidence m (a i) := fun _ h => Finset.mem_biUnion.mpr ⟨q,hqi,h⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_le_card hs
  have h3 := hm i hiN
  have h4 : 0 < C.card := Finset.card_pos.mpr ⟨i,hi⟩
  have h5 : 0 < (m q).card := Finset.card_pos.mpr ⟨t,ht⟩
  rw [Finset.card_erase_of_mem hi] at h1
  change C.card-1 ≤ _ at h1
  rw [Finset.card_erase_of_mem ht]
  change C.card + _ ≤ i
  omega

theorem append_old_count {a y : ℕ → ℕ} {n i : ℕ} (hi : i < n) (hpre : ∀ j < n, y j = a j) :
    (older y (n+1) i).card = (older a n i).card + if 1 < (y n).gcd (a i) then 1 else 0 := by
  rw [← prior_older hi hpre]
  by_cases hs : 1 < (y n).gcd (a i)
  · have hh : 1 < (y n).gcd (y i) := hpre i hi ▸ hs
    simp [older,Finset.range_add_one,Finset.filter_insert,hi.ne',hh,hs]
  · have hh : ¬ 1 < (y n).gcd (y i) := hpre i hi ▸ hs
    simp [older,Finset.range_add_one,Finset.filter_insert,hi.ne',hh,hs]

/-- A usable old-prime slot gives the next value qp. The support at q loses that one slot, and
the formerly unused prime p receives enough new slots to fill the next term's degree. -/
theorem append_dominating_prime {a : ℕ → ℕ} {N p q : ℕ}
    (ha : ∀ i < N, 0 < a i ∧ ¬ (a i).Prime) (hp : p.Prime) (hqp : q < p)
    (hfresh : ∀ i < N, ¬ p ∣ a i) (hdom : Dominates a N q)
    {m : ℕ → Finset ℕ} (hm : profile a N m) :
    ∃ f, Valid f ∧ (∀ i < N, f i = a i) ∧ f N = q*p := by
  obtain ⟨t,ht,hsep⟩ := dominance_slot hm hdom
  obtain ⟨i0,hi0,_⟩ := hdom
  have hq := owner_prime hi0
  let C := owners a N q
  let D := (m q).erase t
  let L := N - (C.card+D.card)
  let K := (m q).sup id + 1
  let F := Finset.Ico K (K+L)
  let m' := fun r => if r=p then F else if r=q then (m r).erase t else m r
  let y := fun j => if j=N then q*p else a j
  have hy : ∀ j < N, y j = a j := fun j hj => if_neg hj.ne
  have hyN : y N = q*p := if_pos rfl
  have hqcap : C.card+D.card ≤ N :=
    (owner_capacity (fun j hj => (ha j hj).1) hm hi0 ht).trans (Finset.mem_range.mp (Finset.mem_filter.mp hi0).1).le
  have hpf : ∀ i < N, p ∉ (a i).primeFactors :=
    fun i hi h => hfresh i hi (Nat.dvd_of_mem_primeFactors h)
  have hdis : Disjoint D F := by
    refine Finset.disjoint_left.mpr fun j hj hF => ?_
    have hlim : j < K := Nat.lt_succ_of_le (Finset.le_sup (f:=id) (Finset.mem_erase.mp hj).2)
    exact hlim.not_ge (Finset.mem_Ico.mp hF).1
  have hnew : profile y (N+1) m' := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | heq
    · have hpi := hpf i hi
      have hbi := (ha i hi).1
      have he : incidence m' (a i) =
          (a i).primeFactors.biUnion (fun r => if r=q then (m r).erase t else m r) := by
        apply Finset.biUnion_congr rfl
        intro r hr
        simp [m',show r≠p by rintro rfl;exact hpi hr]
      rw [append_old_count hi hy,hy i hi,hyN]
      by_cases hqi : q ∈ (a i).primeFactors
      · have ho : i ∈ owners a N q := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hqi⟩
        have hshare := (shared_product_fresh hq hp (hfresh i hi)).mpr (Nat.dvd_of_mem_primeFactors hqi)
        have htm : t ∈ incidence m (a i) := Finset.mem_biUnion.mpr ⟨q,hqi,ht⟩
        have hcpos := Finset.card_pos.mpr ⟨t,htm⟩
        rw [if_pos hshare,he,biUnion_erase_separable _ _ hqi ht (hsep i ho)]
        change (older a N i).card + 1 + ((incidence m (a i)).erase t).card = i
        rw [Finset.card_erase_of_mem htm]
        have := hm i hi
        change (older a N i).card + 1 + ((incidence m (a i)).card-1) = i
        omega
      · have hshare : ¬ 1 < (q*p).gcd (a i) := fun h =>
          hqi (Nat.mem_primeFactors.mpr ⟨hq,(shared_product_fresh hq hp (hfresh i hi)).mp h,hbi.ne'⟩)
        have he' : incidence m' (a i) = incidence m (a i) := by
          rw [he]
          apply Finset.biUnion_congr rfl
          intro r hr
          simp [show r≠q by rintro rfl;exact hqi hr]
        rw [if_neg hshare,Nat.add_zero,he',hm i hi]
    · subst i
      have hlast : older y (N+1) N = C := by
        ext j
        simp only [older,owners,Finset.mem_filter,Finset.mem_range,C]
        constructor
        · rintro ⟨hj,hne,hs⟩
          have h : j < N := by omega
          rw [hy j h,hyN,Nat.gcd_comm] at hs
          exact ⟨h,Nat.mem_primeFactors.mpr ⟨hq,(shared_product_fresh hq hp (hfresh j h)).mp hs,(ha j h).1.ne'⟩⟩
        · rintro ⟨hj,hpr⟩
          refine ⟨by omega,hj.ne,?_⟩
          rw [hy j hj,hyN,Nat.gcd_comm]
          exact (shared_product_fresh hq hp (hfresh j hj)).mpr (Nat.dvd_of_mem_primeFactors hpr)
      have hinc : incidence m' (q*p) = D ∪ F := by
        simp [incidence,Nat.primeFactors_mul hq.ne_zero hp.ne_zero,hq.primeFactors,hp.primeFactors,m',hqp.ne,D]
      rw [hlast,hyN,hinc,Finset.card_union_of_disjoint hdis]
      have hfc : F.card = L := by simp [F]
      rw [hfc]
      dsimp [L];omega
  have hypos : ∀ i < N+1, 0 < y i ∧ ¬ (y i).Prime := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | heq
    · exact hy i hi ▸ ha i hi
    · subst i
      rw [hyN]
      exact ⟨Nat.mul_pos hq.pos hp.pos,by simp [Nat.prime_mul_iff,hq.ne_one,hp.ne_one]⟩
  obtain ⟨f,hf,hpre⟩ := valid_of_profile hypos hnew
  exact ⟨f,hf,fun j hj => (hpre j (by omega)).trans (hy j hj),(hpre N (by omega)).trans hyN⟩

/-- A new prime square can always be appended to an extendible prefix. -/
theorem append_fresh_square {a : ℕ → ℕ} {N p : ℕ} (hp : p.Prime)
    (hfresh : ∀ i < N, ¬ p ∣ a i)
    (hex : ∃ f, Valid f ∧ ∀ i < N, f i = a i) :
    ∃ f, Valid f ∧ (∀ i < N, f i = a i) ∧ f N = p^2 := by
  obtain ⟨g,hg,hpre⟩ := hex
  obtain ⟨m,hm⟩ := profile_of_valid hg hpre
  let y := fun i => if i=N then p^2 else a i
  let m' := fun r => if r=p then Finset.range N else m r
  have hy : ∀ j < N, y j = a j := fun j hj => if_neg hj.ne
  have hyN : y N = p^2 := if_pos rfl
  have hnew : profile y (N+1) m' := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | hei
    · have hnot : p ∉ (a i).primeFactors := fun h => hfresh i hi (Nat.dvd_of_mem_primeFactors h)
      have he : incidence m' (a i) = incidence m (a i) := by
        apply Finset.biUnion_congr rfl
        intro r hr
        simp [m',show r≠p by rintro rfl;exact hnot hr]
      rw [append_old_count hi hy,hy i hi,hyN,Nat.gcd_comm,
        if_neg (fun h => hfresh i hi ((shared_prime_square hp).mp h)),Nat.add_zero,he,hm i hi]
    · subst i
      have ho : older y (N+1) N = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hj',hne,hs⟩ := Finset.mem_filter.mp hj
        have h : j < N := by have := Finset.mem_range.mp hj';omega
        rw [hy j h,hyN] at hs
        exact hfresh j h ((shared_prime_square hp).mp hs)
      simp [ho,hyN,incidence,pow_two,Nat.primeFactors_mul hp.ne_zero hp.ne_zero,hp.primeFactors,m']
  have hpos : ∀ i < N+1, 0 < y i ∧ ¬ (y i).Prime := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | hei
    · exact hy i hi ▸ hpre i hi ▸ hg.1 i
    · subst i
      rw [hyN]
      refine ⟨pow_pos hp.pos _,?_⟩
      simp [pow_two,Nat.prime_mul_iff,hp.ne_one]
  obtain ⟨f,hf,hpre⟩ := valid_of_profile hpos hnew
  exact ⟨f,hf,fun j hj => (hpre j (by omega)).trans (hy j hj),(hpre N (by omega)).trans hyN⟩

/-- Bertrand's postulate gives a polynomial bound for a finite search for the next term. -/
def searchBound (a : ℕ → ℕ) (N : ℕ) := (2 * max 1 ((Finset.range N).sup a))^2

theorem bounded_candidate {a : ℕ → ℕ} {N : ℕ}
    (hex : ∃ f, Valid f ∧ ∀ i < N, f i = a i) :
    ∃ v ≤ searchBound a N, ∃ f, Valid f ∧ (∀ i < N, f i = a i) ∧ f N = v := by
  let M := max 1 ((Finset.range N).sup a)
  have hpos : M ≠ 0 := by simp [M]
  obtain ⟨p,hp,hlarge,hbound⟩ := Nat.exists_prime_lt_and_le_two_mul M hpos
  refine ⟨p^2,Nat.pow_le_pow_left hbound 2,append_fresh_square hp ?_ hex⟩
  intro i hi hd
  obtain ⟨f,hf,hpre⟩ := hex
  have ha : 0 < a i := hpre i hi ▸ (hf.1 i).1
  have hl := Nat.le_of_dvd ha hd
  have hu : a i ≤ M := (Finset.le_sup (f:=a) (Finset.mem_range.mpr hi)).trans (le_max_right _ _)
  omega

def possibleNext (a : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.range (searchBound a N+1)).filter fun v =>
    prefixDecision (fun i => if i=N then v else a i) (N+1)

theorem mem_possibleNext {a : ℕ → ℕ} {N v : ℕ} :
    v ∈ possibleNext a N ↔ v ≤ searchBound a N ∧ Candidate a N v := by
  simp only [possibleNext,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  rw [prefixDecision_spec,finite_list_iff]
  rfl

def calculateNext (a : ℕ → ℕ) (N : ℕ) : ℕ :=
  if h : (possibleNext a N).Nonempty then (possibleNext a N).min' h else 0

theorem calculateNext_spec {a : ℕ → ℕ} {N : ℕ}
    (hex : ∃ f, Valid f ∧ ∀ i < N, f i = a i) :
    Candidate a N (calculateNext a N) ∧ ∀ v, Candidate a N v → calculateNext a N ≤ v := by
  obtain ⟨v,hb,hv⟩ := bounded_candidate hex
  have hn : (possibleNext a N).Nonempty := ⟨v,mem_possibleNext.mpr ⟨hb,(candidate_iff _ _ _).mpr hv⟩⟩
  have hmem : calculateNext a N ∈ possibleNext a N := by
    simpa [calculateNext,hn] using Finset.min'_mem (possibleNext a N) hn
  obtain ⟨hub,hcan⟩ := mem_possibleNext.mp hmem
  refine ⟨hcan,fun w hw => ?_⟩
  by_cases hb : w ≤ searchBound a N
  · have hm := Finset.min'_le (possibleNext a N) w (mem_possibleNext.mpr ⟨hb,hw⟩)
    simpa [calculateNext,hn] using hm
  · omega

def computedPrefix : ℕ → List ℕ
  | 0 => []
  | n+1 => computedPrefix n ++ [calculateNext (listed (computedPrefix n)) n]

def computedTerm (n : ℕ) : ℕ := calculateNext (listed (computedPrefix n)) n

@[simp] theorem computed_length (n : ℕ) : (computedPrefix n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [computedPrefix,ih]

theorem agrees_computed (n : ℕ) : ∀ i < n, listed (computedPrefix n) i = computedTerm i := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | hei
    · simpa [computedPrefix,listed,List.getElem?_append,computed_length,hi] using ih i hi
    · subst i
      simp [computedPrefix,computedTerm,listed]

theorem computed_extendible (n : ℕ) : ∃ f, Valid f ∧ ∀ i < n, f i = computedTerm i := by
  induction n with
  | zero => exact valid_of_profile (by simp) (m:=fun _ => ∅) (by simp [profile])
  | succ n ih =>
    obtain ⟨g,hg,hpre⟩ := ih
    have hex : ∃ f, Valid f ∧ ∀ i < n, f i = listed (computedPrefix n) i :=
      ⟨g,hg,fun i hi => (hpre i hi).trans (agrees_computed n i hi).symm⟩
    obtain ⟨f,hf,hpre,hn⟩ := (candidate_iff _ _ _).mp (calculateNext_spec hex).1
    refine ⟨f,hf,fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | hei
    · exact (hpre i hi).trans (agrees_computed n i hi)
    · exact hei ▸ hn

theorem computed_lex : IsLexEarliest computedTerm := by
  intro n
  let S : Set ℕ := {v | ∃ f, Valid f ∧ (∀ i < n, f i = computedTerm i) ∧ f n = v}
  change computedTerm n = sInf S
  obtain ⟨g,hg,hpre⟩ := computed_extendible n
  have hex : ∃ f, Valid f ∧ ∀ i < n, f i = listed (computedPrefix n) i :=
    ⟨g,hg,fun i hi => (hpre i hi).trans (agrees_computed n i hi).symm⟩
  obtain ⟨can,hmin⟩ := calculateNext_spec hex
  obtain ⟨f,hf,hpre,hn⟩ := (candidate_iff _ _ _).mp can
  have hmem : computedTerm n ∈ S := ⟨f,hf,fun i hi => (hpre i hi).trans (agrees_computed n i hi),hn⟩
  refine Nat.le_antisymm ?_ (Nat.sInf_le hmem)
  obtain ⟨f,hf,hpre,hv⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,hmem⟩)
  exact hmin _ ((candidate_iff _ _ _).mpr ⟨f,hf,fun i hi =>
    (hpre i hi).trans (agrees_computed n i hi).symm,hv⟩)

theorem unique_computed {a : ℕ → ℕ} (ha : IsLexEarliest a) : a = computedTerm := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [ha n,computed_lex n]
    congr 1
    ext v
    constructor <;> rintro ⟨f,hf,hpre,hv⟩
    · exact ⟨f,hf,fun i hi => (hpre i hi).trans (ih i hi),hv⟩
    · exact ⟨f,hf,fun i hi => (hpre i hi).trans (ih i hi).symm,hv⟩

/-- This extendible prefix fails the earlier-minimality condition in H3. -/
def obstructPrefix : List ℕ := [1,4,15,91,429,770]

def obstructValue (x i : ℕ) : ℕ := if i=6 then x else listed obstructPrefix i

def obstructSet (k : ℕ) : Finset ℕ := (Finset.range 7).filter fun i => k.testBit i

def ObstructReject (x code : ℕ) : Prop :=
  if code=0 then x=0 ∨ x.Prime
  else if code<8 then code-1 < (older (obstructValue x) 7 (code-1)).card
  else
    let a := (code-8)%7
    let T := obstructSet ((code-8)/7)
    obstructValue x a ∣ (∏ i ∈ T, obstructValue x i)^9 ∧
    (∑ i ∈ T, (i - (older (obstructValue x) 7 i).card)) <
      a - (older (obstructValue x) 7 a).card

instance (x code : ℕ) : Decidable (ObstructReject x code) := by unfold ObstructReject;infer_instance

theorem obstruct_sound {v code : ℕ} (h : ObstructReject v code)
    (hc : Candidate (listed obstructPrefix) 6 v) : False := by
  obtain ⟨f,hf,hpre,hv⟩ := (candidate_iff _ _ _).mp hc
  have he : ∀ i < 7, f i = obstructValue v i := by
    intro i hi
    by_cases h : i = 6
    · simpa [obstructValue,h] using hv
    · simpa [obstructValue,h] using hpre i (by omega)
  unfold ObstructReject at h
  split_ifs at h with hc hc'
  · exact h.elim (fun h => (hf.1 6).1.ne' (hv.trans h)) (fun h => (hf.1 6).2 (hv ▸ h))
  · have hl := older_le hf 7 (code-1)
    rw [prior_older (by omega : code-1 < 7) he] at hl
    exact h.not_ge hl
  · let a := (code-8)%7
    let T := obstructSet ((code-8)/7)
    obtain ⟨hdiv,hsum⟩ := h
    have ha : a < 7 := Nat.mod_lt _ (by decide)
    have hT : ∀ i ∈ T, i < 7 := fun _ hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hcover : ∀ p ∈ (f a).primeFactors, ∃ i ∈ T, p ∣ f i := by
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hd : p ∣ obstructValue v a := he a ha ▸ Nat.dvd_of_mem_primeFactors hp
      obtain ⟨j,hj,hj'⟩ := (hprime.prime.dvd_finsetProd_iff (obstructValue v)).mp
        (hprime.dvd_of_dvd_pow (hd.trans hdiv))
      exact ⟨j,hj,he j (hT j hj) ▸ hj'⟩
    have bound := cover_bound hf T hT hcover
    rw [prior_older ha he] at bound
    have hsum' : ∑ i ∈ T, (i - (older f 7 i).card) =
        ∑ i ∈ T, (i - (older (obstructValue v) 7 i).card) :=
      Finset.sum_congr rfl fun i hi => by rw [prior_older (hT i hi) he]
    rw [hsum'] at bound
    exact hsum.not_ge bound

def obstructCodes : Array ℕ := #[0, 14, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 3, 2, 3, 2, 0, 2, 0, 2, 3, 2, 3, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 320, 2, 3, 2, 0, 2, 3, 2, 3, 2, 0, 2, 0, 2, 3, 2, 3, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 182, 2, 0, 2, 3, 2, 0, 2, 3, 2, 3, 2, 0, 2, 70, 2, 3, 2, 3, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 3, 2, 3, 2, 320, 2, 347, 2, 3, 2, 3, 2, 0, 2, 3, 2, 0, 2, 320, 2, 3, 2, 0, 2, 0, 2, 3, 2, 126, 2, 3, 2, 3, 2, 0, 2, 0, 2, 3, 2, 3, 2, 0, 2, 3, 2, 320, 2, 0, 2, 3, 2, 0, 2, 223, 2, 3, 2, 0, 2, 3, 2, 3, 2, 0, 2, 0, 2, 3, 2, 3, 2, 347, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 320, 2, 3, 2, 3, 2, 347, 2, 0, 2, 3, 2, 3, 2, 320, 2, 3, 2, 223, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 3, 2, 3, 2, 0, 2, 0, 2, 3, 2, 3, 2, 223, 2, 3, 2, 0, 2, 347, 2, 3, 2, 0, 2, 320, 2, 3, 2, 0, 2, 3, 2, 3, 2, 0, 2, 0, 2, 3, 2, 3, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 320, 2]

set_option maxRecDepth 8192 in
private theorem obstruction_0 : ∀ j : Fin 16,
    ObstructReject (0+j) (obstructCodes[0+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_16 : ∀ j : Fin 16,
    ObstructReject (16+j) (obstructCodes[16+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_32 : ∀ j : Fin 16,
    ObstructReject (32+j) (obstructCodes[32+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_48 : ∀ j : Fin 16,
    ObstructReject (48+j) (obstructCodes[48+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_64 : ∀ j : Fin 16,
    ObstructReject (64+j) (obstructCodes[64+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_80 : ∀ j : Fin 16,
    ObstructReject (80+j) (obstructCodes[80+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_96 : ∀ j : Fin 16,
    ObstructReject (96+j) (obstructCodes[96+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_112 : ∀ j : Fin 16,
    ObstructReject (112+j) (obstructCodes[112+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_128 : ∀ j : Fin 16,
    ObstructReject (128+j) (obstructCodes[128+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_144 : ∀ j : Fin 16,
    ObstructReject (144+j) (obstructCodes[144+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_160 : ∀ j : Fin 16,
    ObstructReject (160+j) (obstructCodes[160+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_176 : ∀ j : Fin 16,
    ObstructReject (176+j) (obstructCodes[176+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_192 : ∀ j : Fin 16,
    ObstructReject (192+j) (obstructCodes[192+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_208 : ∀ j : Fin 16,
    ObstructReject (208+j) (obstructCodes[208+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_224 : ∀ j : Fin 16,
    ObstructReject (224+j) (obstructCodes[224+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_240 : ∀ j : Fin 16,
    ObstructReject (240+j) (obstructCodes[240+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_256 : ∀ j : Fin 16,
    ObstructReject (256+j) (obstructCodes[256+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_272 : ∀ j : Fin 16,
    ObstructReject (272+j) (obstructCodes[272+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruction_288 : ∀ j : Fin 1,
    ObstructReject (288+j) (obstructCodes[288+j.val]?.getD 0) := by decide

set_option maxRecDepth 8192 in
private theorem obstruct_checks (v : ℕ) (hv : v < 289) : ObstructReject v (obstructCodes[v]?.getD 0) := by
  by_cases h0 : v < 16
  · have h := obstruction_0 ⟨v-0,by omega⟩
    change ObstructReject (0+(v-0)) (obstructCodes[0+(v-0)]?.getD 0) at h
    simpa only [show 0+(v-0)=v by omega] using h
  by_cases h16 : v < 32
  · have h := obstruction_16 ⟨v-16,by omega⟩
    change ObstructReject (16+(v-16)) (obstructCodes[16+(v-16)]?.getD 0) at h
    simpa only [show 16+(v-16)=v by omega] using h
  by_cases h32 : v < 48
  · have h := obstruction_32 ⟨v-32,by omega⟩
    change ObstructReject (32+(v-32)) (obstructCodes[32+(v-32)]?.getD 0) at h
    simpa only [show 32+(v-32)=v by omega] using h
  by_cases h48 : v < 64
  · have h := obstruction_48 ⟨v-48,by omega⟩
    change ObstructReject (48+(v-48)) (obstructCodes[48+(v-48)]?.getD 0) at h
    simpa only [show 48+(v-48)=v by omega] using h
  by_cases h64 : v < 80
  · have h := obstruction_64 ⟨v-64,by omega⟩
    change ObstructReject (64+(v-64)) (obstructCodes[64+(v-64)]?.getD 0) at h
    simpa only [show 64+(v-64)=v by omega] using h
  by_cases h80 : v < 96
  · have h := obstruction_80 ⟨v-80,by omega⟩
    change ObstructReject (80+(v-80)) (obstructCodes[80+(v-80)]?.getD 0) at h
    simpa only [show 80+(v-80)=v by omega] using h
  by_cases h96 : v < 112
  · have h := obstruction_96 ⟨v-96,by omega⟩
    change ObstructReject (96+(v-96)) (obstructCodes[96+(v-96)]?.getD 0) at h
    simpa only [show 96+(v-96)=v by omega] using h
  by_cases h112 : v < 128
  · have h := obstruction_112 ⟨v-112,by omega⟩
    change ObstructReject (112+(v-112)) (obstructCodes[112+(v-112)]?.getD 0) at h
    simpa only [show 112+(v-112)=v by omega] using h
  by_cases h128 : v < 144
  · have h := obstruction_128 ⟨v-128,by omega⟩
    change ObstructReject (128+(v-128)) (obstructCodes[128+(v-128)]?.getD 0) at h
    simpa only [show 128+(v-128)=v by omega] using h
  by_cases h144 : v < 160
  · have h := obstruction_144 ⟨v-144,by omega⟩
    change ObstructReject (144+(v-144)) (obstructCodes[144+(v-144)]?.getD 0) at h
    simpa only [show 144+(v-144)=v by omega] using h
  by_cases h160 : v < 176
  · have h := obstruction_160 ⟨v-160,by omega⟩
    change ObstructReject (160+(v-160)) (obstructCodes[160+(v-160)]?.getD 0) at h
    simpa only [show 160+(v-160)=v by omega] using h
  by_cases h176 : v < 192
  · have h := obstruction_176 ⟨v-176,by omega⟩
    change ObstructReject (176+(v-176)) (obstructCodes[176+(v-176)]?.getD 0) at h
    simpa only [show 176+(v-176)=v by omega] using h
  by_cases h192 : v < 208
  · have h := obstruction_192 ⟨v-192,by omega⟩
    change ObstructReject (192+(v-192)) (obstructCodes[192+(v-192)]?.getD 0) at h
    simpa only [show 192+(v-192)=v by omega] using h
  by_cases h208 : v < 224
  · have h := obstruction_208 ⟨v-208,by omega⟩
    change ObstructReject (208+(v-208)) (obstructCodes[208+(v-208)]?.getD 0) at h
    simpa only [show 208+(v-208)=v by omega] using h
  by_cases h224 : v < 240
  · have h := obstruction_224 ⟨v-224,by omega⟩
    change ObstructReject (224+(v-224)) (obstructCodes[224+(v-224)]?.getD 0) at h
    simpa only [show 224+(v-224)=v by omega] using h
  by_cases h240 : v < 256
  · have h := obstruction_240 ⟨v-240,by omega⟩
    change ObstructReject (240+(v-240)) (obstructCodes[240+(v-240)]?.getD 0) at h
    simpa only [show 240+(v-240)=v by omega] using h
  by_cases h256 : v < 272
  · have h := obstruction_256 ⟨v-256,by omega⟩
    change ObstructReject (256+(v-256)) (obstructCodes[256+(v-256)]?.getD 0) at h
    simpa only [show 256+(v-256)=v by omega] using h
  by_cases h272 : v < 288
  · have h := obstruction_272 ⟨v-272,by omega⟩
    change ObstructReject (272+(v-272)) (obstructCodes[272+(v-272)]?.getD 0) at h
    simpa only [show 272+(v-272)=v by omega] using h
  by_cases h288 : v < 289
  · have h := obstruction_288 ⟨v-288,by omega⟩
    change ObstructReject (288+(v-288)) (obstructCodes[288+(v-288)]?.getD 0) at h
    simpa only [show 288+(v-288)=v by omega] using h
  omega

set_option maxRecDepth 8192 in
/-- Without lexicographic minimality of the preceding values, the next unrestricted minimum
really can be a fresh prime square. The preceding values diverge at index 2. -/
theorem forced_square_prefix :
    IsLeast {v : ℕ | Candidate (listed obstructPrefix) 6 v} (17^2) := by
  constructor
  · refine ⟨[1,4,15,91,429,770,289,77,289,289,289,289,289,289],?_⟩
    decide
  · intro v hv
    by_contra! h
    have h' : v < 289 := h
    exact obstruct_sound (obstruct_checks v h') hv


/-- If q has just one owner and its only partner also occurred at an earlier index,
the later owner's remaining degree exceeds the partner's capacity. -/
theorem singleton_dominates {a : ℕ → ℕ} {N q s i j : ℕ}
    (hpos : ∀ k < N, 0 < a k) (hji : j < i) (hi : i < N)
    (hroom : (older a N j).card ≤ j)
    (hown : owners a N q = {i}) (hpair : (a i).primeFactors = {q,s})
    (hs : s ∈ (a j).primeFactors) (hne : s ≠ q) :
    Dominates a N q := by
  classical
  have hj : j < N := hji.trans hi
  have hsi : s ∈ (a i).primeFactors := by simp [hpair]
  have hiC : i ∈ owners a N s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hsi⟩
  have hjC : j ∈ owners a N s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hs⟩
  have sub {u : ℕ} (hu : s ∈ (a u).primeFactors) :
      (owners a N s).erase u ⊆ older a N u := by
    intro k hk
    obtain ⟨hne',hk⟩ := Finset.mem_erase.mp hk
    obtain ⟨hkN,hsk⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hkN,hne',(gcd_gt_iff (hpos k (Finset.mem_range.mp hkN))).mpr ?_⟩
    exact ⟨s,Nat.prime_of_mem_primeFactors hu,Nat.dvd_of_mem_primeFactors hsk,
      Nat.dvd_of_mem_primeFactors hu⟩
  have he : older a N i = (owners a N s).erase i := by
    refine Finset.Subset.antisymm ?_ (sub hsi)
    intro k hk
    obtain ⟨hkN,hki,hg⟩ := Finset.mem_filter.mp hk
    obtain ⟨r,hr,hrk,hri⟩ := (gcd_gt_iff (hpos k (Finset.mem_range.mp hkN))).mp hg
    have hrk' := Nat.mem_primeFactors.mpr ⟨hr,hrk,(hpos k (Finset.mem_range.mp hkN)).ne'⟩
    have hri' := Nat.mem_primeFactors.mpr ⟨hr,hri,(hpos i hi).ne'⟩
    rw [hpair] at hri'
    rcases Finset.mem_insert.mp hri' with hq | hs'
    · subst r
      have hkq : k ∈ owners a N q := Finset.mem_filter.mpr ⟨hkN,hrk'⟩
      rw [hown,Finset.mem_singleton] at hkq
      exact (hki hkq).elim
    · obtain rfl := Finset.mem_singleton.mp hs'
      exact Finset.mem_erase.mpr ⟨hki,Finset.mem_filter.mpr ⟨hkN,hrk'⟩⟩
  have hle := Finset.card_le_card (sub hs)
  rw [Finset.card_erase_of_mem hjC] at hle
  have hdeg : deficit a N j < deficit a N i := by
    unfold deficit
    rw [he,Finset.card_erase_of_mem hiC]
    omega
  have hp : partners a N q = {s} := by simp [partners,hown,hpair,hne.symm]
  refine ⟨i,by simp [hown],fun _ => deficit a N j,?_,?_⟩
  · intro r hr
    obtain rfl : r=s := by simpa [hp] using hr
    exact ⟨j,hj,hs,le_rfl⟩
  · simpa [hp] using hdeg

/-- Every finite initial segment of the mathematical greedy sequence has an admissible witness. -/
theorem lex_witness {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    ∃ f, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = a n := by
  obtain rfl := unique_computed ha
  obtain ⟨f,hf,hpre⟩ := computed_extendible (n+1)
  exact ⟨f,hf,fun i hi => hpre i (by omega),hpre n (by omega)⟩

/-- Keeping the prime support and positivity/compositeness of one value preserves admissibility. -/
theorem replace_support {f : ℕ → ℕ} (hf : Valid f) {i v : ℕ}
    (hv : 0 < v ∧ ¬ v.Prime)
    (hs : ∀ r, r.Prime → (r ∣ v ↔ r ∣ f i)) :
    Valid (fun j => if j=i then v else f j) := by
  let g := fun j => if j=i then v else f j
  have hpos : ∀ j, 0 < g j ∧ ¬ (g j).Prime := by
    intro j
    by_cases h : j=i
    · simpa [g,h] using hv
    · simpa [g,h] using hf.1 j
  have hdiv : ∀ r, r.Prime → ∀ j, r ∣ g j ↔ r ∣ f j := by
    intro r hr j
    by_cases h : j=i
    · simpa [g,h] using hs r hr
    · simp [g,h]
  refine ⟨hpos,fun j => ?_⟩
  have he : Nei g j = Nei f j := by
    ext k
    change (k ≠ j ∧ 1 < (g k).gcd (g j)) ↔ k ≠ j ∧ 1 < (f k).gcd (f j)
    rw [gcd_gt_iff (hpos k).1,gcd_gt_iff (hf.1 k).1]
    constructor <;> rintro ⟨hne,r,hr,hk,hj⟩
    · exact ⟨hne,r,hr,(hdiv r hr k).mp hk,(hdiv r hr j).mp hj⟩
    · exact ⟨hne,r,hr,(hdiv r hr k).mpr hk,(hdiv r hr j).mpr hj⟩
  change (Nei g j).encard=j
  rw [he]
  exact hf.2 j

/-- A repeated prime factor forces the entire greedy term to be that prime's square. -/
theorem repeated_factor_square {a : ℕ → ℕ} (ha : IsLexEarliest a) {n p : ℕ}
    (hp : p.Prime) (hd : p^2 ∣ a n) : a n = p^2 := by
  obtain ⟨f,hf,hpre,hn⟩ := lex_witness ha n
  obtain ⟨k,hk⟩ := hd
  by_contra hne
  have hkpos : 0 < k := by
    by_contra! h
    have hz : a n = 0 := by simp [hk,show k=0 by omega]
    exact (hf.1 n).1.ne' (hn.trans hz)
  have hkone : k ≠ 1 := by rintro rfl;simp [hk] at hne
  let v := p*k
  have hv : 0 < v ∧ ¬ v.Prime := by
    refine ⟨Nat.mul_pos hp.pos hkpos,?_⟩
    simp [v,Nat.prime_mul_iff,hp.ne_one,hkone]
  have hs : ∀ r, r.Prime → (r ∣ v ↔ r ∣ f n) := by
    intro r hr
    rw [hn,hk]
    simp [v,pow_two,hr.dvd_mul]
  have hle := lex_le ha (replace_support hf hv hs) (i:=n) (fun j hj => by
    simpa [hj.ne] using hpre j hj)
  have hle' : a n ≤ v := by simpa using hle
  have hgt : v < a n := by
    rw [hk,pow_two,Nat.mul_assoc]
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.mul_pos hp.pos hkpos)
  omega

/-- A fresh prime gives a universal square upper bound at the next greedy index. -/
theorem lex_fresh_bound {a : ℕ → ℕ} (ha : IsLexEarliest a) {n p : ℕ}
    (hp : p.Prime) (hnew : ∀ i < n, ¬ p ∣ a i) : a n ≤ p^2 := by
  obtain ⟨g,hg,hpre,_⟩ := lex_witness ha n
  obtain ⟨f,hf,hpre,hn⟩ := append_fresh_square hp hnew ⟨g,hg,hpre⟩
  exact (lex_le ha hf hpre).trans_eq hn

/-- At the first appearance of q, every smaller prime has already appeared. -/
theorem no_skipped_prime {a : ℕ → ℕ} (ha : IsLexEarliest a) {n p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hqv : q ∣ a n)
    (hqnew : ∀ i < n, ¬ q ∣ a i) : ∃ i < n, p ∣ a i := by
  by_contra! hnew
  obtain ⟨f,hf,hpre,hn⟩ := lex_witness ha n
  by_cases hpv : p ∣ a n
  · have hc := (Nat.coprime_primes hp hq).mpr hpq.ne
    have hmul := hc.mul_dvd_of_dvd_of_dvd hpv hqv
    have hle := Nat.le_of_dvd (hn ▸ (hf.1 n).1) hmul
    have hlt : p^2 < p*q := by rw [pow_two];exact Nat.mul_lt_mul_of_pos_left hpq hp.pos
    exact hlt.not_ge (hle.trans (lex_fresh_bound ha hp hnew))
  · obtain ⟨r,hr,hfix,hdec,_⟩ := prime_swap_principle hq hp hpq
    have hle := lex_le ha (hr f hf) (i:=n) (fun j hj => by
      exact (hfix _ (hf.1 j).1.ne' (hpre j hj ▸ hqnew j hj) (hpre j hj ▸ hnew j hj)).trans (hpre j hj))
    rw [← hn] at hle
    exact (hdec _ (hf.1 n).1.ne' (hn ▸ hqv) (hn ▸ hpv)).not_ge hle

/-- Every greedy term is squarefree or the square of a prime. -/
theorem squarefree_or_prime_square {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    Squarefree (a n) ∨ ∃ p, p.Prime ∧ a n = p^2 := by
  by_cases hs : Squarefree (a n)
  · exact Or.inl hs
  · rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,hd⟩ := hs
    have hp' : Nat.Prime p := hp
    exact Or.inr ⟨p,hp',repeated_factor_square ha hp' (by simpa [pow_two] using hd)⟩

/-- Every first appearance of a prime closes the next gap in the ordered prime list. -/
theorem introduced_prime_initial_segment {a : ℕ → ℕ} (ha : IsLexEarliest a) {n q : ℕ}
    (hq : q.Prime) (hqv : q ∣ a n) (hqnew : ∀ i < n, ¬ q ∣ a i)
    {r : ℕ} (hr : r.Prime) : (∃ i < n, r ∣ a i) ↔ r < q := by
  constructor
  · rintro ⟨i,hi,hrv⟩
    by_contra! hle
    have hlt : q < r := lt_of_le_of_ne hle (by rintro rfl;exact hqnew i hi hrv)
    let e : ∃ k, r ∣ a k := ⟨i,hrv⟩
    let j := Nat.find e
    have hj : j ≤ i := Nat.find_min' e hrv
    obtain ⟨k,hk,hd⟩ := no_skipped_prime ha hq hr hlt (Nat.find_spec e)
      (fun k hk => Nat.find_min e hk)
    exact hqnew k (hk.trans_le hj |>.trans hi) hd
  · intro h
    exact no_skipped_prime ha hr hq h hqv hqnew

/-- If the term introducing q is not its square, it is q times a squarefree old part
strictly between 1 and q. -/
theorem new_prime_cofactor {a : ℕ → ℕ} (ha : IsLexEarliest a) {n q : ℕ}
    (hq : q.Prime) (hd : q ∣ a n) (hfresh : ∀ i < n, ¬ q ∣ a i) (hne : a n ≠ q^2) :
    ∃ k, a n = q*k ∧ 1 < k ∧ k < q ∧ Squarefree (a n) ∧
      ∀ r, r.Prime → r ∣ k → ∃ j < n, r ∣ a j := by
  have hdiv := hd
  obtain ⟨k,hk⟩ := hdiv
  obtain ⟨f,hf,_,hn⟩ := lex_witness ha n
  have hpos : 0 < a n ∧ ¬ (a n).Prime := hn ▸ hf.1 n
  have hsmall : k < q := by
    have h := (lex_fresh_bound ha hq hfresh).lt_of_ne hne
    rw [hk,pow_two] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have hbig : 1 < k := by
    by_contra! h
    interval_cases k <;> simp_all
  have hsf : Squarefree (a n) := by
    rcases squarefree_or_prime_square ha n with h | ⟨p,hp,h⟩
    · exact h
    · have hqp : q ∣ p := hq.dvd_of_dvd_pow (h ▸ hd)
      have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      subst p
      contradiction
  refine ⟨k,hk,hbig,hsmall,hsf,?_⟩
  intro r hr hrk
  exact (introduced_prime_initial_segment ha hq hd hfresh hr).mpr
    ((Nat.le_of_dvd (by omega) hrk).trans_lt hsmall)

/-- Admissibility forbids equal values at distinct indices, since equal values have the
same neighbours once each vertex itself is included. -/
theorem valid_injective {f : ℕ → ℕ} (hf : Valid f) : Function.Injective f := by
  intro i j heq
  by_cases hone : f i = 1
  · have hi := hf.2 i
    have hj := hf.2 j
    have hjone : f j=1 := heq ▸ hone
    simp [hone] at hi
    simp [hjone] at hj
    exact_mod_cast hi.symm.trans hj
  · have hbig : 1 < f i := by have := (hf.1 i).1;omega
    have hs (k : ℕ) (hk : 1 < f k) :
        insert k (Nei f k) = {u : ℕ | 1 < (f u).gcd (f k)} := by
      ext t
      by_cases he : t=k
      · simp [he,hk]
      · simp [Nei,he]
    have hset : insert i (Nei f i) = insert j (Nei f j) := by
      rw [hs i hbig,hs j (heq ▸ hbig),heq]
    have hc := congrArg Set.encard hset
    rw [Set.encard_insert_of_notMem (by simp [Nei]),Set.encard_insert_of_notMem (by simp [Nei]),
      show (Nei f i).encard = (i:ℕ∞) from hf.2 i,
      show (Nei f j).encard = (j:ℕ∞) from hf.2 j] at hc
    exact Nat.succ.inj (by exact_mod_cast hc)

theorem lex_injective {a : ℕ → ℕ} (ha : IsLexEarliest a) : Function.Injective a := by
  intro i j he
  obtain ⟨f,hf,hpre,_⟩ := lex_witness ha (max i j + 1)
  apply valid_injective hf
  rw [hpre i (by omega),hpre j (by omega),he]

/-- Every prime p occurs by index p². If it were absent that long, all of the first
p²+1 greedy values would have to be distinct positive integers at most p². -/
theorem prime_appears_by_square {a : ℕ → ℕ} (ha : IsLexEarliest a) {p : ℕ} (hp : p.Prime) :
    ∃ i ≤ p^2, p ∣ a i := by
  by_contra! hnew
  have hb (i : Fin (p^2+1)) : 0 < a i ∧ a i ≤ p^2 := by
    obtain ⟨f,hf,_,hi⟩ := lex_witness ha i
    refine ⟨hi ▸ (hf.1 i).1,lex_fresh_bound ha hp ?_⟩
    exact fun j hj => hnew j (by have := i.isLt;omega)
  let F : Fin (p^2+1) → Fin (p^2) := fun i => ⟨a i-1,by have := hb i;omega⟩
  have hinj : Function.Injective F := by
    intro i j he
    have hh := congrArg Fin.val he
    change a i-1 = a j-1 at hh
    have hi := hb i;have hj := hb j
    exact Fin.ext (lex_injective ha (by omega))
  have hc := Fintype.card_le_of_injective F hinj
  simp at hc

end A395970Carriers

/-- Dominant-prime augmentation produces the claimed strictly smaller finite seed. -/
theorem OMA.solution : OMA.R_oeis_a395970_R1_H3_R1.H1 := by
  intro a n p q hp hqp hfresh hdom hc
  change A395970Carriers.Dominates a n q at hdom
  change A395970Carriers.Candidate a n (p^2) at hc
  change A395970Carriers.Candidate a n (q*p)
  obtain ⟨f,hf,hpre,_⟩ := (A395970Carriers.candidate_iff _ _ _).mp hc
  obtain ⟨m,hm⟩ := A395970Carriers.profile_of_valid hf hpre
  exact (A395970Carriers.candidate_iff _ _ _).mpr
    (A395970Carriers.append_dominating_prime (fun i hi => hpre i hi ▸ hf.1 i) hp hqp hfresh hdom hm)
