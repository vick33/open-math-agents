import OMAStatements.S_oeis_a109385

/-!
Symmetric prime-implicant counts grow under insertion of a rank.
The weighted maximal-run framework was documented by @BulletproofXXII
in note #511541 and by Igarashi (1980). The previous kernel-checked
doubling proof of @intellicoins1 appears in note #689023.
Source problem: https://lefttosolve.com/p/oeis-a109385
Lean formalization of this insertion argument by @vick33.
-/

open Finset
open scoped BigOperators

namespace A109385SymmetricInsertion

open OMA.S_oeis_a109385

private def rankTruth (n : ℕ) (s : ℕ → Bool) : TruthSet n :=
  (assignments n).filter (fun x => s x.card = true)

@[simp] private theorem mem_rankTruth {n : ℕ} (s : ℕ → Bool) (x : Assignment n) :
    x ∈ rankTruth n s ↔ s x.card = true := by
  simp [rankTruth, assignments]

private def Run (n : ℕ) (s : ℕ → Bool) (a b : ℕ) : Prop :=
  a ≤ b ∧ b ≤ n ∧ (∀ k ∈ Icc a b, s k = true) ∧
    (a = 0 ∨ s (a - 1) = false) ∧ (b = n ∨ s (b + 1) = false)

private theorem intermediate_assignment {n : ℕ} {lo hi : Assignment n}
    (hsub : lo ⊆ hi) {k : ℕ} (hl : lo.card ≤ k) (hh : k ≤ hi.card) :
    ∃ x : Assignment n, lo ⊆ x ∧ x ⊆ hi ∧ x.card = k := by
  have hc : k - lo.card ≤ (hi \ lo).card := by
    rw [card_sdiff_of_subset hsub]
    omega
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq hc
  have hdis : Disjoint lo t := by
    apply disjoint_left.mpr
    intro x hx hxt
    exact (mem_sdiff.mp (hts hxt)).2 hx
  refine ⟨lo ∪ t, subset_union_left, ?_, ?_⟩
  · exact union_subset hsub (hts.trans sdiff_subset)
  · rw [card_union_of_disjoint hdis, ht]
    omega

private theorem implicant_rank_iff {n : ℕ} (s : ℕ → Bool) (lo hi : Assignment n) :
    implicant (rankTruth n s) lo hi = true ↔
      lo ⊆ hi ∧ ∀ k ∈ Icc lo.card hi.card, s k = true := by
  unfold implicant
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨hsub, h⟩
    refine ⟨hsub, ?_⟩
    intro k hk
    obtain ⟨x, hl, hh, hxc⟩ := intermediate_assignment hsub (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    simpa [hxc] using h x (mem_powerset.mpr hh) hl
  · rintro ⟨hsub, h⟩
    refine ⟨hsub, ?_⟩
    intro x hx hx'
    simpa using h x.card (mem_Icc.mpr
      ⟨card_le_card hx', card_le_card (mem_powerset.mp hx)⟩)

private def PrimeFace {n : ℕ} (f : TruthSet n) (lo hi : Assignment n) : Prop :=
  implicant f lo hi = true ∧
    (∀ i ∈ lo, implicant f (lo.erase i) hi = false) ∧
    (∀ i ∈ Finset.univ \ hi, implicant f lo (insert i hi) = false)

private theorem prime_face_run {n : ℕ} (s : ℕ → Bool) (lo hi : Assignment n)
    (hsub : lo ⊆ hi) :
    PrimeFace (rankTruth n s) lo hi ↔ Run n s lo.card hi.card := by
  have hh : hi.card ≤ n := by simpa using (card_le_univ hi)
  have hl : lo.card ≤ hi.card := card_le_card hsub
  have lower_test {i : Fin n} (hiL : i ∈ lo)
      (hm : ∀ k ∈ Icc lo.card hi.card, s k = true) :
      implicant (rankTruth n s) (lo.erase i) hi = true ↔ s (lo.card - 1) = true := by
    rw [implicant_rank_iff, card_erase_of_mem hiL]
    constructor
    · intro h
      exact h.2 _ (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    · intro hs
      refine ⟨(erase_subset _ _).trans hsub, fun k hk => ?_⟩
      obtain ⟨hk0, hk1⟩ := mem_Icc.mp hk
      by_cases h : lo.card ≤ k
      · exact hm k (mem_Icc.mpr ⟨h, hk1⟩)
      · have hk' : k = lo.card - 1 := by omega
        simpa [hk'] using hs
  have upper_test {i : Fin n} (hiU : i ∉ hi)
      (hm : ∀ k ∈ Icc lo.card hi.card, s k = true) :
      implicant (rankTruth n s) lo (insert i hi) = true ↔ s (hi.card + 1) = true := by
    rw [implicant_rank_iff, card_insert_of_notMem hiU]
    constructor
    · intro h
      exact h.2 _ (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    · intro hs
      refine ⟨hsub.trans (subset_insert _ _), fun k hk => ?_⟩
      obtain ⟨hk0, hk1⟩ := mem_Icc.mp hk
      by_cases h : k ≤ hi.card
      · exact hm k (mem_Icc.mpr ⟨hk0, h⟩)
      · have hk' : k = hi.card + 1 := by omega
        simpa [hk'] using hs
  constructor
  · rintro ⟨hImp, hDown, hUp⟩
    have hm := ((implicant_rank_iff s _ _).mp hImp).2
    refine ⟨hl, hh, hm, ?_, ?_⟩
    · by_cases h0 : lo.card = 0
      · exact Or.inl h0
      right
      obtain ⟨i, hiL⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
      rw [← Bool.not_eq_true, ← lower_test hiL hm, hDown i hiL]
      decide
    · by_cases hN : hi.card = n
      · exact Or.inl hN
      right
      obtain ⟨i, hiU, hiH⟩ := exists_mem_notMem_of_card_lt_card
        (show hi.card < (univ : Finset (Fin n)).card by simp; omega)
      rw [← Bool.not_eq_true, ← upper_test hiH hm, hUp i (mem_sdiff.mpr ⟨hiU, hiH⟩)]
      decide
  · rintro ⟨_, _, hm, hDown, hUp⟩
    refine ⟨(implicant_rank_iff s _ _).mpr ⟨hsub, hm⟩, ?_, ?_⟩
    · intro i hiL
      have h0 := (card_pos.mpr ⟨i, hiL⟩).ne'
      rw [← Bool.not_eq_true, lower_test hiL hm, hDown.resolve_left h0]
      decide
    · intro i hiU
      have hiH := (mem_sdiff.mp hiU).2
      have hcard : hi.card < n := by
        simpa using (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨subset_univ hi, fun h => hiH (h.symm ▸ (mem_univ i))⟩ :
            hi ⊂ (univ : Finset (Fin n))))
      rw [← Bool.not_eq_true, upper_test hiH hm, hUp.resolve_left hcard.ne]
      decide

private def weight (n a b : ℕ) : ℕ := n.choose b * b.choose a

private noncomputable def runs (n : ℕ) (s : ℕ → Bool) : Finset (ℕ × ℕ) := by
  classical
  exact ((range (n + 1)) ×ˢ (range (n + 1))).filter
    (fun ba => Run n s ba.2 ba.1)

private theorem mem_runs {n : ℕ} {s : ℕ → Bool} {a b : ℕ} :
    (b, a) ∈ runs n s ↔ Run n s a b := by
  classical
  unfold runs
  simp only [mem_filter, mem_product, mem_range]
  refine ⟨And.right, fun h => ?_⟩
  have ha := h.1
  have hb := h.2.1
  exact ⟨⟨by omega, by omega⟩, h⟩

private theorem prime_count_eq_weighted_runs (n : ℕ) (s : ℕ → Bool) :
    primeCount (rankTruth n s) = ∑ ba ∈ runs n s, weight n ba.2 ba.1 := by
  classical
  let value (b : ℕ) := ∑ a ∈ range (n + 1), if Run n s a b then b.choose a else 0
  have hInner (hi : Assignment n) :
      ((hi.powerset.filter fun lo => PrimeFace (rankTruth n s) lo hi).card) = value hi.card := by
    let lows := hi.powerset.filter fun lo => PrimeFace (rankTruth n s) lo hi
    have hmap : (lows : Set (Assignment n)).MapsTo (fun lo => lo.card) (range (n + 1)) := by
      intro lo _
      change lo.card ∈ range (n + 1)
      exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ lo))
    rw [show (hi.powerset.filter fun lo => PrimeFace (rankTruth n s) lo hi) = lows from rfl,
      card_eq_sum_card_fiberwise hmap]
    apply sum_congr rfl
    intro a ha
    by_cases hr : Run n s a hi.card
    · rw [if_pos hr, ← card_powersetCard a hi]
      congr
      ext lo
      simp only [lows, mem_filter, mem_powerset, mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, _⟩, hc⟩
        exact ⟨hsub, hc⟩
      · rintro ⟨hsub, hc⟩
        exact ⟨⟨hsub, (prime_face_run s lo hi hsub).mpr (hc.symm ▸ hr)⟩, hc⟩
    · rw [if_neg hr]
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro lo h
      simp only [lows, mem_filter, mem_powerset] at h
      exact hr (h.2 ▸ (prime_face_run s lo hi h.1.1).mp h.1.2)
  have hMap : (assignments n : Set (Assignment n)).MapsTo (fun hi => hi.card) (range (n + 1)) := by
    intro hi _
    change hi.card ∈ range (n + 1)
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ hi))
  calc
    primeCount (rankTruth n s) = ∑ hi ∈ assignments n, value hi.card := by
      unfold primeCount
      apply sum_congr rfl
      intro hi _
      rw [← hInner hi]
      congr 1
      ext lo
      simp [PrimeFace]
    _ = ∑ b ∈ range (n + 1), ∑ hi ∈ (assignments n).filter (fun hi => hi.card = b), value hi.card :=
      (sum_fiberwise_of_maps_to hMap (fun hi => value hi.card)).symm
    _ = ∑ b ∈ range (n + 1), n.choose b * value b := by
      apply sum_congr rfl
      intro b _
      have hset : (assignments n).filter (fun hi => hi.card = b) =
          (univ : Assignment n).powersetCard b := by
        ext hi
        simp [assignments]
      calc
        _ = ∑ _hi ∈ (assignments n).filter (fun hi => hi.card = b), value b :=
          sum_congr rfl (by intro hi hhi; rw [(mem_filter.mp hhi).2])
        _ = n.choose b * value b := by rw [hset, sum_const, card_powersetCard]; simp
    _ = ∑ ba ∈ runs n s, weight n ba.2 ba.1 := by
      unfold runs
      rw [sum_filter, sum_product]
      apply sum_congr rfl
      intro b _
      unfold value
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      by_cases ha : Run n s a b <;> simp [ha, weight]

/-- Operation j=0 inserts a false rank at the start. Operation j=n+2
inserts a false rank at the end. Every other operation duplicates rank j-1. -/
private def insertRank (n j : ℕ) (s : ℕ → Bool) (k : ℕ) : Bool :=
  if (j = 0 ∧ k = 0) ∨ (j = n + 2 ∧ k = n + 1) then false
  else if k < j then s k else s (k - 1)

private def insertRun (j : ℕ) (ba : ℕ × ℕ) : ℕ × ℕ :=
  if j ≤ ba.2 then (ba.1 + 1, ba.2 + 1)
  else if ba.1 + 1 < j then ba
  else (ba.1 + 1, ba.2)

private theorem insertRun_valid {n j : ℕ} (hj : j ≤ n + 2) {s : ℕ → Bool} {a b : ℕ}
    (h : Run n s a b) :
    Run (n + 1) (insertRank n j s) (insertRun j (b, a)).2 (insertRun j (b, a)).1 := by
  obtain ⟨hab, hbn, hm, hleft, hright⟩ := h
  by_cases hshift : j ≤ a
  · simp only [insertRun, if_pos hshift]
    refine ⟨by omega, by omega, ?_, Or.inr ?_, ?_⟩
    · intro k hk
      obtain ⟨h0, h1⟩ := mem_Icc.mp hk
      rw [insertRank, if_neg (by omega), if_neg (by omega)]
      exact hm _ (mem_Icc.mpr ⟨by omega, by omega⟩)
    · rw [Nat.add_sub_cancel]
      by_cases ha0 : a = 0
      · have hj0 : j = 0 := by omega
        simp [insertRank, ha0, hj0]
      · rw [insertRank, if_neg (by omega), if_neg (by omega)]
        exact hleft.resolve_left ha0
    · by_cases hb0 : b = n
      · exact Or.inl (by omega)
      · right
        rw [insertRank, if_neg (by omega), if_neg (by omega)]
        simpa [Nat.add_assoc] using hright.resolve_left hb0
  · by_cases hkeep : b + 1 < j
    · simp only [insertRun, if_neg hshift, if_pos hkeep]
      refine ⟨hab, by omega, ?_, ?_, Or.inr ?_⟩
      · intro k hk
        have h1 := (mem_Icc.mp hk).2
        rw [insertRank, if_neg (by omega), if_pos (by omega)]
        exact hm k hk
      · rcases hleft with h0 | hF
        · exact Or.inl h0
        · right
          rw [insertRank, if_neg (by omega), if_pos (by omega)]
          exact hF
      · by_cases hb0 : b = n
        · have hj' : j = n + 2 := by omega
          simp [insertRank, hb0, hj']
        · rw [insertRank, if_neg (by omega), if_pos hkeep]
          exact hright.resolve_left hb0
    · simp only [insertRun, if_neg hshift, if_neg hkeep]
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · intro k hk
        obtain ⟨h0, h1⟩ := mem_Icc.mp hk
        rw [insertRank, if_neg (by omega)]
        split_ifs with h
        · exact hm _ (mem_Icc.mpr ⟨h0, by omega⟩)
        · exact hm _ (mem_Icc.mpr ⟨by omega, by omega⟩)
      · rcases hleft with h0 | hF
        · exact Or.inl h0
        · right
          rw [insertRank, if_neg (by omega), if_pos (by omega)]
          exact hF
      · by_cases hb0 : b = n
        · exact Or.inl (by omega)
        · right
          rw [insertRank, if_neg (by omega), if_neg (by omega)]
          simpa [Nat.add_assoc] using hright.resolve_left hb0

private theorem run_starts_separated {n a b a' b' : ℕ} {s : ℕ → Bool}
    (h : Run n s a b) (h' : Run n s a' b') (hLt : a < a') : a + 1 < a' := by
  by_contra! hle
  have he : a' - 1 = a := by omega
  have htrue := h.2.2.1 a (mem_Icc.mpr ⟨le_rfl, h.1⟩)
  have hfalse := h'.2.2.2.1.resolve_left (by omega)
  rw [he] at hfalse
  exact (by decide : true ≠ false) (htrue.symm.trans hfalse)

private theorem run_end_unique {n a b b' : ℕ} {s : ℕ → Bool}
    (h : Run n s a b) (h' : Run n s a b') : b = b' := by
  have bound {u v : ℕ} (hu : Run n s a u) (hv : Run n s a v) : u ≤ v := by
    by_contra! hlt
    have hv1 := hv.1
    have hun := hu.2.1
    have htrue := hu.2.2.1 (v + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hfalse := hv.2.2.2.2.resolve_left (by omega)
    exact (by decide : true ≠ false) (htrue.symm.trans hfalse)
  exact le_antisymm (bound h h') (bound h' h)

private theorem insertRun_injOn (n j : ℕ) (s : ℕ → Bool) :
    Set.InjOn (insertRun j) (runs n s : Set (ℕ × ℕ)) := by
  intro z hz z' hz' he
  rcases z with ⟨b, a⟩
  rcases z' with ⟨b', a'⟩
  have h := mem_runs.mp (show (b, a) ∈ runs n s from hz)
  have h' := mem_runs.mp (show (b', a') ∈ runs n s from hz')
  have lower (ba : ℕ × ℕ) :
      ba.2 ≤ (insertRun j ba).2 ∧ (insertRun j ba).2 ≤ ba.2 + 1 := by
    unfold insertRun
    split_ifs <;> simp
  have hEq := congrArg Prod.snd he
  obtain ⟨h0, h1⟩ := lower (b, a)
  obtain ⟨h0', h1'⟩ := lower (b', a')
  have ha : a = a' := by
    rcases lt_trichotomy a a' with ha | ha | ha
    · have hgap := run_starts_separated h h' ha
      omega
    · exact ha
    · have hgap := run_starts_separated h' h ha
      omega
  subst a'
  exact Prod.ext (run_end_unique h h') rfl

private theorem inserted_score_le (n j : ℕ) (hj : j ≤ n + 2) (s : ℕ → Bool) :
    (∑ ba ∈ runs n s, weight (n + 1) (insertRun j ba).2 (insertRun j ba).1) ≤
      primeCount (rankTruth (n + 1) (insertRank n j s)) := by
  classical
  rw [prime_count_eq_weighted_runs]
  have hsub : (runs n s).image (insertRun j) ⊆ runs (n + 1) (insertRank n j s) := by
    intro z hz
    obtain ⟨⟨b, a⟩, hba, rfl⟩ := mem_image.mp hz
    exact mem_runs.mpr (insertRun_valid hj (mem_runs.mp hba))
  calc
    _ = ∑ ba ∈ (runs n s).image (insertRun j), weight (n + 1) ba.2 ba.1 :=
      (sum_image (insertRun_injOn n j s)).symm
    _ ≤ _ := sum_le_sum_of_subset hsub

private theorem weight_shift (n a b : ℕ) :
    (a + 1) * weight (n + 1) (a + 1) (b + 1) = (n + 1) * weight n a b := by
  unfold weight
  calc
    _ = (n + 1).choose (b + 1) * ((b + 1).choose (a + 1) * (a + 1)) := by ring
    _ = ((n + 1).choose (b + 1) * (b + 1)) * b.choose a := by
      rw [← Nat.add_one_mul_choose_eq b a]
      ring
    _ = _ := by rw [← Nat.add_one_mul_choose_eq n b]; ring

private theorem weight_keep {n : ℕ} (a : ℕ) {b : ℕ} (hb : b ≤ n) :
    (n - b + 1) * weight (n + 1) a b = (n + 1) * weight n a b := by
  unfold weight
  rw [show n - b + 1 = n + 1 - b by omega]
  calc
    _ = ((n + 1).choose b * (n + 1 - b)) * b.choose a := by ring
    _ = _ := by rw [← Nat.choose_mul_succ_eq n b]; ring

private theorem weight_widen (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (b - a + 1) * weight (n + 1) a (b + 1) = (n + 1) * weight n a b := by
  unfold weight
  rw [show b - a + 1 = b + 1 - a by omega]
  calc
    _ = (n + 1).choose (b + 1) * ((b + 1).choose a * (b + 1 - a)) := by ring
    _ = ((n + 1).choose (b + 1) * (b + 1)) * b.choose a := by
      rw [← Nat.choose_mul_succ_eq b a]
      ring
    _ = _ := by rw [← Nat.add_one_mul_choose_eq n b]; ring

private theorem sum_lifted_weight {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (∑ j ∈ range (n + 3), weight (n + 1) (insertRun j (b, a)).2 (insertRun j (b, a)).1) =
      3 * (n + 1) * weight n a b := by
  have hfun (j : ℕ) :
      weight (n + 1) (insertRun j (b, a)).2 (insertRun j (b, a)).1 =
        if j ≤ a then weight (n + 1) (a + 1) (b + 1)
        else if b + 1 < j then weight (n + 1) a b
        else weight (n + 1) a (b + 1) := by
    unfold insertRun
    split_ifs <;> rfl
  have hshift : ((range (n + 3)).filter fun j => j ≤ a) = range (a + 1) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  have hkeep : (((range (n + 3)).filter fun j => ¬ j ≤ a).filter fun j => b + 1 < j) =
      Icc (b + 2) (n + 2) := by
    ext j
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  have hwide : (((range (n + 3)).filter fun j => ¬ j ≤ a).filter fun j => ¬ b + 1 < j) =
      Icc (a + 1) (b + 1) := by
    ext j
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  simp_rw [hfun]
  simp only [sum_ite, sum_const, nsmul_eq_mul, hshift, hkeep, hwide, card_range, Nat.card_Icc, Nat.cast_id]
  rw [show n + 2 + 1 - (b + 2) = n - b + 1 by omega,
    show b + 1 + 1 - (a + 1) = b - a + 1 by omega,
    weight_shift n a b, weight_keep a hbn, weight_widen n hab]
  ring

private theorem total_insertion_count (n : ℕ) (s : ℕ → Bool) :
    3 * (n + 1) * primeCount (rankTruth n s) ≤
      ∑ j ∈ range (n + 3), primeCount (rankTruth (n + 1) (insertRank n j s)) := by
  rw [prime_count_eq_weighted_runs, mul_sum]
  calc
    _ = ∑ ba ∈ runs n s, ∑ j ∈ range (n + 3),
        weight (n + 1) (insertRun j ba).2 (insertRun j ba).1 := by
      apply sum_congr rfl
      intro ba hba
      rcases ba with ⟨b, a⟩
      exact (sum_lifted_weight (mem_runs.mp hba).1 (mem_runs.mp hba).2.1).symm
    _ = ∑ j ∈ range (n + 3), ∑ ba ∈ runs n s,
        weight (n + 1) (insertRun j ba).2 (insertRun j ba).1 := sum_comm
    _ ≤ _ := sum_le_sum (fun j hj => inserted_score_le n j (by
      have hh := mem_range.mp hj
      omega) s)

private theorem rank_truth_is_symmetric {n : ℕ} (s : ℕ → Bool) :
    symmetric (rankTruth n s) = true := by
  unfold symmetric
  rw [decide_eq_true_iff]
  intro x _ y _ hcard
  simp only [mem_rankTruth, hcard]

private theorem symmetric_is_rank_truth {n : ℕ} {f : TruthSet n}
    (hf : symmetric f = true) : ∃ s : ℕ → Bool, f = rankTruth n s := by
  let s : ℕ → Bool := fun k => decide ((f.filter fun x => x.card = k).Nonempty)
  have hS (k : ℕ) : s k = true ↔ ∃ x ∈ f, x.card = k := by
    simp [s, Finset.Nonempty, and_comm]
  unfold symmetric at hf
  rw [decide_eq_true_iff] at hf
  refine ⟨s, ?_⟩
  ext x
  rw [mem_rankTruth, hS]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyc⟩
    exact (hf x (by simp [assignments]) y (by simp [assignments]) hyc.symm).mpr hy

private theorem rank_truth_mem_symmetric_family (n : ℕ) (s : ℕ → Bool) :
    rankTruth n s ∈ (functionsOn n).filter (fun f => symmetric f = true) := by
  exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), rank_truth_is_symmetric s⟩

/-- The project's exact optimum among symmetric truth tables. -/
def symmetricMaximum (n : ℕ) : ℕ :=
  ((functionsOn n).filter (fun f => symmetric f = true)).sup primeCount

/-- Inserting a rank gives the scaled growth law in every dimension.
There is no finite cutoff in the averaging argument. -/
theorem symmetric_scaled_growth (n : ℕ) :
    3 * (n + 1) * symmetricMaximum n ≤ (n + 3) * symmetricMaximum (n + 1) := by
  classical
  let F := (functionsOn n).filter (fun f => symmetric f = true)
  have hF : F.Nonempty := ⟨rankTruth n (fun _ => false), rank_truth_mem_symmetric_family n _⟩
  obtain ⟨f, hf, he⟩ := F.exists_mem_eq_sup hF primeCount
  have hfSym := (mem_filter.mp (show f ∈ (functionsOn n).filter (fun f => symmetric f = true)
    from hf)).2
  obtain ⟨s, hs⟩ := symmetric_is_rank_truth hfSym
  have hMax : symmetricMaximum n = primeCount (rankTruth n s) := by
    simpa [symmetricMaximum, F, hs] using he
  rw [hMax]
  calc
    _ ≤ ∑ j ∈ range (n + 3), primeCount (rankTruth (n + 1) (insertRank n j s)) :=
      total_insertion_count n s
    _ ≤ ∑ _j ∈ range (n + 3), symmetricMaximum (n + 1) := by
      apply sum_le_sum
      intro j _
      exact le_sup (f := primeCount) (rank_truth_mem_symmetric_family (n + 1) _)
    _ = _ := by simp

/-- In particular, the symmetric optimum at least doubles after adjoining a
variable. This is the pending growth hypothesis of reduction #152527. -/
theorem symmetric_doubling (n : ℕ) (hn : 1 ≤ n) :
    2 * symmetricMaximum n ≤ symmetricMaximum (n + 1) := by
  by_cases hn3 : 3 ≤ n
  · refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < n + 3)
    calc
      (n + 3) * (2 * symmetricMaximum n) = (2 * (n + 3)) * symmetricMaximum n := by ring
      _ ≤ (3 * (n + 1)) * symmetricMaximum n := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (n + 3) * symmetricMaximum (n + 1) := symmetric_scaled_growth n
  · interval_cases n <;> decide

#print axioms prime_count_eq_weighted_runs
#print axioms symmetric_scaled_growth
#print axioms symmetric_doubling

end A109385SymmetricInsertion

