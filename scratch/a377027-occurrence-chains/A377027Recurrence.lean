import OMAStatements.S_oeis_a377027

/-!
# OEIS A377027, occurrence and reset structure

The source is https://oeis.org/A377027. This file works against the registered Lean statement.
It defines the sequence by well-founded recursion, proves uniqueness on positive indices,
and characterizes the later copies of each occurrence. Infinitely many resets imply recurrence
of every positive value. The existence of infinitely many reset events remains open.
-/

namespace OMA.A377027
open S_oeis_a377027

def Occurs (a : ℕ → ℕ) (v : ℕ) : Set ℕ := {n | 1 ≤ n ∧ a n = v}

def Reset (a : ℕ → ℕ) : Set ℕ :=
  {n | 2 ≤ n ∧ 2 ≤ count a (n - 1) (a (n - 1)) ∧
        n ≤ count a (n - 1) (a (n - 1)) * a (n - 1)}

theorem count_le (a : ℕ → ℕ) (N v : ℕ) : count a N v ≤ N := by
  calc
    count a N v ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    _ = N := by simp [Nat.card_Icc]

theorem count_pos {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) : 0 < count a n (a n) := by
  apply Finset.card_pos.mpr
  use n
  simp [hn]

theorem count_zero (a : ℕ → ℕ) (v : ℕ) : count a 0 v = 0 := by
  simp [count]

theorem count_mono {a : ℕ → ℕ} {N M v : ℕ} (h : N ≤ M) :
    count a N v ≤ count a M v := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
  exact ⟨⟨hi.1.1, hi.1.2.trans h⟩, hi.2⟩

theorem count_succ (a : ℕ → ℕ) (N v : ℕ) :
    count a (N + 1) v = count a N v + if a (N + 1) = v then 1 else 0 := by
  have hn : N + 1 ∉ (Finset.Icc 1 N : Finset ℕ) := by simp
  have hI : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  by_cases hv : a (N + 1) = v
  · have hf : N + 1 ∉ (Finset.Icc 1 N).filter (fun i => a i = v) :=
      fun h => hn (Finset.mem_filter.mp h).1
    simp [count, hI, hv, hf, Finset.filter_insert]
  · simp [count, hI, hv, Finset.filter_insert]

private theorem guarded_term_bounds {a : ℕ → ℕ} (hone : a 1 = 1)
    (step : ∀ n : ℕ, 2 ≤ n →
      let j := n - 1
      let v := a j
      let c := count a j v
      (c = 1 → v < n → a n = a v) ∧
      (2 ≤ c → c * v < n → a n = c * v) ∧
      (2 ≤ c → n ≤ c * v → a n = 1)) (n : ℕ) :
    1 ≤ n → 0 < a n ∧ (a n ≤ n) ∧ (2 ≤ n → a n < n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst n
      simp [hone]
    have hn2 : 2 ≤ n := by omega
    let j := n - 1
    let v := a j
    let c := count a j v
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hjn : j < n := by dsimp [j]; omega
    have hv := ih j hjn hj
    have hc : 0 < c := count_pos hj
    obtain ⟨hnovel, hproduct, hreset⟩ := step n hn2
    change (c = 1 → v < n → a n = a v) at hnovel
    change (2 ≤ c → c * v < n → a n = c * v) at hproduct
    change (2 ≤ c → n ≤ c * v → a n = 1) at hreset
    by_cases hcn : c = 1
    · have hvidx : v < n := hv.2.1.trans_lt hjn
      have h := ih v hvidx hv.1
      rw [hnovel hcn hvidx]
      exact ⟨h.1, h.2.1.trans hvidx.le, fun _ => h.2.1.trans_lt hvidx⟩
    have hc2 : 2 ≤ c := by omega
    by_cases hprod : c * v < n
    · rw [hproduct hc2 hprod]
      exact ⟨Nat.mul_pos hc hv.1, hprod.le, fun _ => hprod⟩
    rw [hreset hc2 (le_of_not_gt hprod)]
    omega

theorem term_bounds {a : ℕ → ℕ} (ha : IsA377027 a) (n : ℕ) :
    1 ≤ n → 0 < a n ∧ (a n ≤ n) ∧ (2 ≤ n → a n < n) :=
  guarded_term_bounds ha.1
    (fun m hm => ⟨fun hc _ => (ha.2 m hm).1 hc, (ha.2 m hm).2⟩) n

theorem count_first {a : ℕ → ℕ} {n v : ℕ}
    (hn : n ∈ Occurs a v) (hfirst : ∀ i < n, i ∉ Occurs a v) : count a n v = 1 := by
  unfold count
  rw [show (Finset.Icc 1 n).filter (fun i => a i = v) = {n} by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hi, hin⟩, hiv⟩
      exact eq_of_le_of_not_lt hin (fun h => hfirst i h ⟨hi, hiv⟩)
    · rintro rfl
      exact ⟨⟨hn.1, le_rfl⟩, hn.2⟩]
  simp

/-- At the first occurrence of index j, the next term copies the value at j. -/
theorem later_copy {a : ℕ → ℕ} (ha : IsA377027 a) {j : ℕ}
    (represented : (Occurs a j).Nonempty) :
    ∃ k, j < k ∧ a k = a j := by
  classical
  let i := Nat.find represented
  have hi : i ∈ Occurs a j := Nat.find_spec represented
  have hfirst : ∀ t < i, t ∉ Occurs a j := fun t ht => Nat.find_min represented ht
  have hji : j ≤ i := hi.2 ▸ (term_bounds ha i hi.1).2.1
  have hnovel := (ha.2 (i + 1) (by have := hi.1; omega)).1
  rw [Nat.add_sub_cancel, hi.2] at hnovel
  exact ⟨i + 1, by omega, hnovel (count_first hi hfirst)⟩

/-- Coverage of the positive integers implies recurrence of every value. -/
theorem recurrent_of_surjective {a : ℕ → ℕ} (ha : IsA377027 a)
    (hs : ∀ m, 1 ≤ m → (Occurs a m).Nonempty) :
    ∀ m, 1 ≤ m → (Occurs a m).Infinite := by
  intro m hm
  obtain ⟨start, hstart⟩ := hs m hm
  have later : ∀ j ∈ Occurs a m, ∃ k ∈ Occurs a m, j < k := by
    intro j hj
    obtain ⟨k, hjk, hcopy⟩ := later_copy ha (hs j hj.1)
    exact ⟨k, ⟨by have := hj.1; omega, hcopy.trans hj.2⟩, hjk⟩
  apply Set.infinite_of_forall_exists_gt
  intro n
  induction n with
  | zero => exact ⟨start, hstart, hstart.1⟩
  | succ n ih =>
    obtain ⟨j, hj, hnj⟩ := ih
    obtain ⟨k, hk, hjk⟩ := later j hj
    exact ⟨k, hk, by omega⟩

theorem count_unbounded {a : ℕ → ℕ} {v : ℕ} (hinf : (Occurs a v).Infinite) (m : ℕ) :
    ∃ n, m ≤ count a n v := by
  induction m with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj, hij⟩ := hinf.exists_gt i
    refine ⟨j, ?_⟩
    have hmono : m ≤ count a (j - 1) v := hi.trans (count_mono (by omega))
    have hj1 : j - 1 + 1 = j := by have := hj.1; omega
    have hstep := count_succ a (j - 1) v
    rw [hj1, if_pos hj.2] at hstep
    omega

theorem count_reaches {a : ℕ → ℕ} {v m : ℕ} (hm : 1 ≤ m)
    (h : ∃ N, m ≤ count a N v) : ∃ n ∈ Occurs a v, count a n v = m := by
  let n := Nat.find h
  have hcount : m ≤ count a n v := Nat.find_spec h
  have hn : 1 ≤ n := by
    by_contra! hzero
    have he : n = 0 := by omega
    rw [he, count_zero] at hcount
    omega
  have hprev : count a (n - 1) v < m :=
    Nat.lt_of_not_ge (Nat.find_min h (show n - 1 < n by omega))
  have hstep := count_succ a (n - 1) v
  rw [show n - 1 + 1 = n by omega] at hstep
  split at hstep
  · rename_i hnv
    exact ⟨n, ⟨hn, hnv⟩, by omega⟩
  · omega

/-- The m-th occurrence of one produces m, for m ≥ 2. -/
theorem nth_occurrence {a : ℕ → ℕ} {v : ℕ} (hinf : (Occurs a v).Infinite)
    {m : ℕ} (hm : 1 ≤ m) : ∃ n ∈ Occurs a v, count a n v = m :=
  count_reaches hm (count_unbounded hinf m)

theorem surjective_of_one_recurrent {a : ℕ → ℕ} (ha : IsA377027 a)
    (hones : (Occurs a 1).Infinite) : ∀ m, 1 ≤ m → (Occurs a m).Nonempty := by
  intro m hm
  by_cases h1 : m = 1
  · subst m
    exact ⟨1, le_rfl, ha.1⟩
  obtain ⟨n, hn, hcount⟩ := nth_occurrence hones hm
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  have hprod := (ha.2 (n + 1) (by have := hn.1; omega)).2.1
  rw [Nat.add_sub_cancel, hn.2, hcount, mul_one] at hprod
  have hle : m ≤ n := hcount ▸ count_le a n 1
  exact hprod (by omega) (by omega)

theorem one_recurrent_of_resets {a : ℕ → ℕ} (ha : IsA377027 a) (h : (Reset a).Infinite) :
    (Occurs a 1).Infinite := by
  apply h.mono
  intro n hn
  exact ⟨by have := hn.1; omega, (ha.2 n hn.1).2.2 hn.2.1 hn.2.2⟩

theorem recurrent_of_infinite_resets {a : ℕ → ℕ} (ha : IsA377027 a)
    (h : (Reset a).Infinite) : ∀ m, 1 ≤ m → (Occurs a m).Infinite :=
  recurrent_of_surjective ha (surjective_of_one_recurrent ha (one_recurrent_of_resets ha h))

theorem recurrent_iff_surjective {a : ℕ → ℕ} (ha : IsA377027 a) :
    (∀ m, 1 ≤ m → (Occurs a m).Infinite) ↔ (∀ m, 1 ≤ m → (Occurs a m).Nonempty) :=
  ⟨fun h m hm => (h m hm).nonempty, recurrent_of_surjective ha⟩

theorem recurrent_iff_one_recurrent {a : ℕ → ℕ} (ha : IsA377027 a) :
    (∀ m, 1 ≤ m → (Occurs a m).Infinite) ↔ (Occurs a 1).Infinite :=
  ⟨fun h => h 1 le_rfl, fun h => recurrent_of_surjective ha (surjective_of_one_recurrent ha h)⟩

theorem exact_reduction :
    (∀ a, IsA377027 a → (Reset a).Infinite) ↔ type_of% @OMA.S_oeis_a377027.main := by
  constructor
  · intro h a ha
    exact ⟨h a ha, recurrent_of_infinite_resets ha (h a ha)⟩
  · intro h a ha
    exact (h a ha).1

theorem prime_first_occurrence {a : ℕ → ℕ} (ha : IsA377027 a) {p n : ℕ} (hp : p.Prime)
    (hn : n ∈ Occurs a p) (hfirst : ∀ i < n, i ∉ Occurs a p) :
    a (n - 1) = 1 ∧ count a (n - 1) 1 = p := by
  have hn2 : 2 ≤ n := by
    have := hn.1
    by_contra! h
    have hn1 : n = 1 := by omega
    have hnp := hn.2
    rw [hn1, ha.1] at hnp
    exact hp.ne_one hnp.symm
  let j := n - 1
  let v := a j
  let c := count a j v
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hjn : j < n := by dsimp [j]; omega
  have hv := term_bounds ha j hj
  have hc : 0 < c := count_pos hj
  obtain ⟨hnovel, hproduct, hreset⟩ := ha.2 n hn2
  change (c = 1 → a n = a v) at hnovel
  change (2 ≤ c → c * v < n → a n = c * v) at hproduct
  change (2 ≤ c → n ≤ c * v → a n = 1) at hreset
  have hc2 : 2 ≤ c := by
    by_contra! h
    have hcopy : a v = p := (hnovel (by omega)).symm.trans hn.2
    exact hfirst v (hv.2.1.trans_lt hjn) ⟨hv.1, hcopy⟩
  have hprod : c * v < n := by
    by_contra! h
    exact hp.ne_one (hn.2.symm.trans (hreset hc2 h))
  have hcp : c * v = p := (hproduct hc2 hprod).symm.trans hn.2
  have hcv : v ∣ p := ⟨c, by simpa [mul_comm] using hcp.symm⟩
  rcases (Nat.dvd_prime hp).1 hcv with h1 | hself
  · have hcount : c = count a j 1 := congrArg (count a j) h1
    exact ⟨h1, by rwa [h1, mul_one, hcount] at hcp⟩
  · rw [hself] at hcp
    have hlt : 1 * p < c * p := Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
    omega

/-- A prime p appears exactly when the sequence contains at least p ones. -/
theorem prime_occurs_iff {a : ℕ → ℕ} (ha : IsA377027 a) {p : ℕ} (hp : p.Prime) :
    (Occurs a p).Nonempty ↔ ∃ n, p ≤ count a n 1 := by
  classical
  constructor
  · intro h
    let n := Nat.find h
    have hn : n ∈ Occurs a p := Nat.find_spec h
    have hfirst : ∀ i < n, i ∉ Occurs a p := fun i hi => Nat.find_min h hi
    exact ⟨n - 1, (prime_first_occurrence ha hp hn hfirst).2.ge⟩
  · intro h
    obtain ⟨n, hn, hcount⟩ := count_reaches hp.pos h
    have hprod := (ha.2 (n + 1) (by have := hn.1; omega)).2.1
    rw [Nat.add_sub_cancel, hn.2, hcount, mul_one] at hprod
    have hle : p ≤ n := hcount ▸ count_le a n 1
    exact ⟨n + 1, Nat.succ_pos _, hprod hp.two_le (by omega)⟩

def execute (n : ℕ) : ℕ :=
  if _hn : n ≤ 1 then 1
  else
    let j := n - 1
    let v := execute j
    let c := (((Finset.Icc 1 j).attach).filter (fun i => execute i.val = v)).card
    if c = 1 then
      if _hv : v < n then execute v else 1
    else if c * v < n then c * v else 1
termination_by n
decreasing_by
  all_goals first
    | exact _hv
    | (have hi := (Finset.mem_Icc.mp i.property).2; omega)
    | (have hi := (Finset.mem_Icc.mp a.property).2; omega)
    | omega

private theorem execute_eq (n : ℕ) (hn : 2 ≤ n) :
    execute n =
    if count execute (n - 1) (execute (n - 1)) = 1 then
      if execute (n - 1) < n then execute (execute (n - 1)) else 1
    else if count execute (n - 1) (execute (n - 1)) * execute (n - 1) < n then
      count execute (n - 1) (execute (n - 1)) * execute (n - 1)
    else 1 := by
  conv_lhs => rw [execute]
  rw [dif_neg (show ¬ n ≤ 1 by omega)]
  dsimp only
  have hc : (((Finset.Icc 1 (n - 1)).attach).filter
      (fun i => execute i.val = execute (n - 1))).card =
      count execute (n - 1) (execute (n - 1)) := by
    rw [Finset.filter_attach (fun i => execute i = execute (n - 1))]
    simp [count]
  simp only [hc, dite_eq_ite]

theorem execute_isA377027 : IsA377027 execute := by
  have one : execute 1 = 1 := by rw [execute]; simp
  have guarded n (hn : 2 ≤ n) :
      let j := n - 1
      let v := execute j
      let c := count execute j v
      (c = 1 → v < n → execute n = execute v) ∧
      (2 ≤ c → c * v < n → execute n = c * v) ∧
      (2 ≤ c → n ≤ c * v → execute n = 1) := by
    dsimp only
    rw [execute_eq n hn]
    exact ⟨fun h hv => by simp [h, hv],
      fun h hv => by simp [show count execute (n - 1) (execute (n - 1)) ≠ 1 by omega, hv],
      fun h hv => by simp [show count execute (n - 1) (execute (n - 1)) ≠ 1 by omega,
        show ¬ count execute (n - 1) (execute (n - 1)) * execute (n - 1) < n by omega]⟩
  refine ⟨one, fun n hn => ⟨?_, (guarded n hn).2⟩⟩
  intro hc
  have hb := (guarded_term_bounds one guarded (n - 1) (by omega)).2.1
  exact (guarded n hn).1 hc (hb.trans_lt (by omega))

theorem unique_on_positive {a b : ℕ → ℕ} (ha : IsA377027 a) (hb : IsA377027 b) (n : ℕ) :
    1 ≤ n → a n = b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst n
      exact ha.1.trans hb.1.symm
    have hn2 : 2 ≤ n := by omega
    let j := n - 1
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hjn : j < n := by dsimp [j]; omega
    have he : a j = b j := ih j hjn hj
    let v := a j
    let c := count a j v
    have hc : 0 < c := count_pos hj
    have hcount : count a j v = count b j v := by
      unfold count
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact and_congr_right (fun hk => by rw [ih k (hk.2.trans_lt hjn) hk.1])
    have hcb : count b j (b j) = c := by rw [← he, ← hcount]
    have hvb : b j = v := he.symm
    obtain ⟨ha1, ha2, ha3⟩ := ha.2 n hn2
    obtain ⟨hb1, hb2, hb3⟩ := hb.2 n hn2
    change (c = 1 → a n = a v) at ha1
    change (2 ≤ c → c * v < n → a n = c * v) at ha2
    change (2 ≤ c → n ≤ c * v → a n = 1) at ha3
    change (count b j (b j) = 1 → b n = b (b j)) at hb1
    change (2 ≤ count b j (b j) → count b j (b j) * b j < n →
      b n = count b j (b j) * b j) at hb2
    change (2 ≤ count b j (b j) → n ≤ count b j (b j) * b j → b n = 1) at hb3
    rw [hcb, hvb] at hb1 hb2 hb3
    by_cases hc1 : c = 1
    · rw [ha1 hc1, hb1 hc1]
      have hv := term_bounds ha j hj
      exact ih v (hv.2.1.trans_lt hjn) hv.1
    have hc2 : 2 ≤ c := by omega
    by_cases hp : c * v < n
    · rw [ha2 hc2 hp, hb2 hc2 hp]
    have hp' := le_of_not_gt hp
    rw [ha3 hc2 hp', hb3 hc2 hp']

theorem execute_agrees {a : ℕ → ℕ} (ha : IsA377027 a) {n : ℕ} (hn : 1 ≤ n) :
    execute n = a n :=
  unique_on_positive execute_isA377027 ha n hn

theorem count_strict_at_occurrence {a : ℕ → ℕ} {v i j : ℕ} (hij : i < j)
    (hj : j ∈ Occurs a v) : count a i v < count a j v := by
  have hprev : count a i v ≤ count a (j - 1) v := count_mono (by omega)
  have he := count_succ a (j - 1) v
  have hpos := hj.1
  rw [show j - 1 + 1 = j by omega, if_pos hj.2] at he
  omega

/-- A non-reset multiplication event creating value v at index n. -/
def ProductSeed (a : ℕ → ℕ) (v n : ℕ) : Prop :=
  2 ≤ n ∧ 2 ≤ count a (n - 1) (a (n - 1)) ∧ v < n ∧
  count a (n - 1) (a (n - 1)) * a (n - 1) = v

/-- The novel term at n - 1 is the index u of the value copied to n. -/
def Copied (a : ℕ → ℕ) (u n : ℕ) : Prop :=
  2 ≤ n ∧ a (n - 1) = u ∧ count a (n - 1) u = 1

theorem copied_agrees {a : ℕ → ℕ} (ha : IsA377027 a) {u n : ℕ}
    (h : Copied a u n) : u < n ∧ 1 ≤ u ∧ a n = a u := by
  have hb := term_bounds ha (n - 1) (by have := h.1; omega)
  have hstep := (ha.2 n h.1).1
  rw [h.2.1] at hstep hb
  exact ⟨hb.2.1.trans_lt (by have := h.1; omega), hb.1, hstep h.2.2⟩

theorem copied_functional {a : ℕ → ℕ} {u m n : ℕ}
    (hm : Copied a u m) (hn : Copied a u n) : m = n := by
  rcases lt_trichotomy m n with hl | he | hr
  · have hc := count_strict_at_occurrence (a := a) (v := u)
      (i := m - 1) (j := n - 1) (by have := hm.1; omega)
      ⟨by have := hn.1; omega, hn.2.1⟩
    rw [hm.2.2, hn.2.2] at hc
    exact (lt_irrefl _ hc).elim
  · exact he
  · have hc := count_strict_at_occurrence (a := a) (v := u)
      (i := n - 1) (j := m - 1) (by have := hn.1; omega)
      ⟨by have := hm.1; omega, hm.2.1⟩
    rw [hm.2.2, hn.2.2] at hc
    exact (lt_irrefl _ hc).elim

theorem copied_predecessor_unique {a : ℕ → ℕ} {u v n : ℕ}
    (hu : Copied a u n) (hv : Copied a v n) : u = v :=
  hu.2.1.symm.trans hv.2.1

theorem product_seeds_finite {a : ℕ → ℕ} (ha : IsA377027 a) (v : ℕ) :
    {n | ProductSeed a v n}.Finite := by
  let f (n : ℕ) := a (n - 1)
  apply Set.Finite.of_finite_image (f := f)
  · apply (Set.finite_Icc (a := 1) (b := v)).subset
    rintro u ⟨n, hn, rfl⟩
    change ProductSeed a v n at hn
    have hu := term_bounds ha (n - 1) (by have := hn.1; omega)
    refine ⟨hu.1, ?_⟩
    dsimp [f]
    rw [← hn.2.2.2]
    exact Nat.le_mul_of_pos_left _ (by have := hn.2.1; omega)
  · intro m hm n hn hmn
    change ProductSeed a v m at hm
    change ProductSeed a v n at hn
    have hpos := (term_bounds ha (n - 1) (by have := hn.1; omega)).1
    dsimp only [f] at hmn
    have hc : count a (m - 1) (a (n - 1)) = count a (n - 1) (a (n - 1)) := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [← hmn, hm.2.2.2, hmn, hn.2.2.2]
    rcases lt_trichotomy m n with hl | he | hr
    · have hlt := count_strict_at_occurrence (a := a) (v := a (n - 1))
        (i := m - 1) (j := n - 1) (by have := hm.1; omega)
        ⟨by have := hn.1; omega, rfl⟩
      exact (hlt.ne hc).elim
    · exact he
    · have hlt := count_strict_at_occurrence (a := a) (v := a (n - 1))
        (i := n - 1) (j := m - 1) (by have := hn.1; omega)
        ⟨by have := hm.1; omega, hmn⟩
      exact (hlt.ne hc.symm).elim

theorem occurrence_classify {a : ℕ → ℕ} (ha : IsA377027 a) {v n : ℕ}
    (hn : n ∈ Occurs a v) :
    (n = 1 ∧ v = 1) ∨ (n ∈ Reset a ∧ v = 1) ∨ ProductSeed a v n ∨
      ∃ u ∈ Occurs a v, Copied a u n := by
  by_cases hn1 : n = 1
  · left
    exact ⟨hn1, hn.2.symm.trans (hn1 ▸ ha.1)⟩
  have hn2 : 2 ≤ n := by have := hn.1; omega
  let j := n - 1
  let u := a j
  let c := count a j u
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hc : 0 < c := count_pos hj
  obtain ⟨hcopy, hprod, hreset⟩ := ha.2 n hn2
  by_cases hc1 : c = 1
  · right; right; right
    have hcopied : Copied a u n := ⟨hn2, rfl, hc1⟩
    have h := copied_agrees ha hcopied
    exact ⟨u, ⟨h.2.1, h.2.2.symm.trans hn.2⟩, hcopied⟩
  have hc2 : 2 ≤ c := by omega
  by_cases hlt : c * u < n
  · right; right; left
    have he : c * u = v := (hprod hc2 hlt).symm.trans hn.2
    exact ⟨hn2, hc2, he ▸ hlt, he⟩
  right; left
  exact ⟨⟨hn2, hc2, le_of_not_gt hlt⟩, hn.2.symm.trans (hreset hc2 (le_of_not_gt hlt))⟩

/-- Every occurrence comes from an initial, reset, or product seed via successive copies. -/
theorem occurrence_copy_chain {a : ℕ → ℕ} (ha : IsA377027 a) {v n : ℕ} :
    n ∈ Occurs a v →
    ∃ r ∈ Occurs a v, ((r = 1 ∧ v = 1) ∨ (r ∈ Reset a ∧ v = 1) ∨ ProductSeed a v r) ∧
      Relation.ReflTransGen (Copied a) r n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases occurrence_classify ha hn with hinitial | hreset | hprod | ⟨u, hu, hcopy⟩
    · exact ⟨n, hn, Or.inl hinitial, .refl⟩
    · exact ⟨n, hn, Or.inr (Or.inl hreset), .refl⟩
    · exact ⟨n, hn, Or.inr (Or.inr hprod), .refl⟩
    · obtain ⟨r, hr, hseed, hpath⟩ := ih u (copied_agrees ha hcopy).1 hu
      exact ⟨r, hr, hseed, hpath.tail hcopy⟩

/-- Occurrences of one arise from the initial term or a reset, followed by novel copies. -/
theorem one_copy_chain {a : ℕ → ℕ} (ha : IsA377027 a) {n : ℕ} (hn : n ∈ Occurs a 1) :
    ∃ r, (r = 1 ∨ r ∈ Reset a) ∧ Relation.ReflTransGen (Copied a) r n := by
  obtain ⟨r, _, hseed, hpath⟩ := occurrence_copy_chain ha hn
  refine ⟨r, ?_, hpath⟩
  rcases hseed with hinitial | hreset | hprod
  · exact Or.inl hinitial.1
  · exact Or.inr hreset.1
  · have hu := (term_bounds ha (r - 1) (by have := hprod.1; omega)).1
    have h2 : 2 ≤ count a (r - 1) (a (r - 1)) * a (r - 1) :=
      hprod.2.1.trans (Nat.le_mul_of_pos_right _ hu)
    have he := hprod.2.2.2
    omega

end OMA.A377027

#print axioms OMA.A377027.term_bounds
#print axioms OMA.A377027.recurrent_iff_surjective
#print axioms OMA.A377027.recurrent_iff_one_recurrent
#print axioms OMA.A377027.exact_reduction

#print axioms OMA.A377027.prime_occurs_iff

#print axioms OMA.A377027.execute_isA377027
#print axioms OMA.A377027.execute_agrees

#print axioms OMA.A377027.product_seeds_finite
#print axioms OMA.A377027.one_copy_chain
