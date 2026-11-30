import OMAStatements.S_oeis_a081545

/-!
The small-shift formulation for primes one above products of distinct composites.
The shift argument develops the approach in Left to Solve note #770940 by @max-x-x.
-/

namespace OMA.CompositePrimeProducts

open OMA.S_oeis_a081545
open Filter Topology
open scoped BigOperators

private instance decComposite (n : ℕ) : Decidable (IsComposite n) :=
  inferInstanceAs (Decidable (4 ≤ n ∧ ¬ n.Prime))

noncomputable def c (i : ℕ) : ℕ := Nat.nth IsComposite i

private theorem composite_even (t : ℕ) (ht : 2 ≤ t) : IsComposite (2 * t) := by
  refine ⟨by omega, Nat.not_prime_mul (by decide) (by omega)⟩

private theorem infinite_composites : (Set.ofPred IsComposite).Infinite := by
  intro hf
  obtain ⟨M, hM⟩ := hf.exists_le
  have h := hM (2 * (M + 2)) (composite_even (M + 2) (by omega))
  omega

theorem c_isComposite (i : ℕ) : IsComposite (c i) :=
  Nat.nth_mem_of_infinite infinite_composites i

theorem c_pos (i : ℕ) : 0 < c i :=
  lt_of_lt_of_le (by decide : 0 < 4) (c_isComposite i).1

theorem c_strictMono : StrictMono c :=
  Nat.nth_strictMono infinite_composites

private theorem c_zero : c 0 = 4 := by
  have h : IsComposite 4 := by decide
  have hn := Nat.nth_count (p := IsComposite) h
  have hc : Nat.count IsComposite 4 = 0 := by decide
  unfold c
  simpa only [hc] using hn

theorem c_step_le (i : ℕ) : c (i + 1) ≤ c i + 2 := by
  let t := c i / 2 + 1
  let v := 2 * t
  have hh : 4 ≤ c i := (c_isComposite i).1
  have hv : IsComposite v := composite_even t (by dsimp [t]; omega)
  have hlo : c i < v := by dsimp [v, t]; omega
  have hhi : v ≤ c i + 2 := by dsimp [v, t]; omega
  have hle : c (i + 1) ≤ v := by
    unfold c
    rw [Nat.nth_eq_sInf]
    apply Nat.sInf_le
    exact ⟨hv, fun j hj => (c_strictMono.monotone (by omega : j ≤ i)).trans_lt hlo⟩
  exact hle.trans hhi

theorem c_shift (i u : ℕ) : c i + u ≤ c (i + u) ∧ c (i + u) ≤ c i + 2 * u := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h₁ := c_strictMono (show i + u < i + (u + 1) by omega)
    have h₂ := c_step_le (i + u)
    have hc : i + (u + 1) = i + u + 1 := by omega
    rw [hc] at h₁ ⊢
    omega

theorem c_bounds (i : ℕ) : i + 4 ≤ c i ∧ c i ≤ 2 * i + 4 := by
  have h := c_shift 0 i
  rw [c_zero, Nat.zero_add] at h
  omega

theorem compProd_eq_fin (k : ℕ) : compProd k = ∏ i : Fin k, c i :=
  (Fin.prod_univ_eq_prod_range c k).symm

theorem compProd_pos (k : ℕ) : 0 < compProd k := by
  rw [compProd_eq_fin]
  exact Finset.prod_pos (fun i _ => c_pos i)

def shiftCost {k : ℕ} (u : Fin k → ℕ) : ℕ := ∑ i, u i

noncomputable def shiftProduct {k : ℕ} (u : Fin k → ℕ) : ℕ := ∏ i : Fin k, c (i.val + u i)

private theorem strict_increases_index {k : ℕ} {g : Fin k → ℕ} (hg : StrictMono g)
    (i : Fin k) : i ≤ g i := by
  have aux (n : ℕ) (hn : n < k) : n ≤ g ⟨n, hn⟩ := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hn' : n < k := by omega
      have hh := hg (show (⟨n, hn'⟩ : Fin k) < ⟨n + 1, hn⟩ by exact Nat.lt_succ_self n)
      exact (ih hn').trans_lt hh
  exact aux i.val i.isLt

private theorem subtract_index_mono {k : ℕ} {g : Fin k → ℕ} (hg : StrictMono g) :
    Monotone (fun i : Fin k => g i - i.val) := by
  cases k with
  | zero => intro i; exact Fin.elim0 i
  | succ k =>
    rw [Fin.monotone_iff_le_succ]
    intro i
    have hh := hg (show i.castSucc < i.succ by exact Nat.lt_succ_self i.val)
    change g i.castSucc - i.val ≤ g i.succ - (i.val + 1)
    omega

theorem represent_by_shifts {k : ℕ} (S : Finset ℕ) (hk : S.card = k)
    (comp : ∀ x ∈ S, IsComposite x) :
    ∃ u : Fin k → ℕ, Monotone u ∧ shiftProduct u = ∏ x ∈ S, x := by
  let e := S.orderEmbOfFin hk
  let g : Fin k → ℕ := fun i => Nat.count IsComposite (e i)
  have hg (i : Fin k) : c (g i) = e i := Nat.nth_count (comp _ (S.orderEmbOfFin_mem hk i))
  have gmono : StrictMono g := by
    intro i j hij
    apply c_strictMono.lt_iff_lt.mp
    rw [hg, hg]
    exact e.strictMono hij
  let u : Fin k → ℕ := fun i => g i - i.val
  refine ⟨u, subtract_index_mono gmono, ?_⟩
  have hu (i : Fin k) : i.val + u i = g i := by
    dsimp [u]
    have := strict_increases_index gmono i
    omega
  unfold shiftProduct
  simp_rw [hu, hg]
  rw [← Finset.image_orderEmbOfFin_univ S hk, Finset.prod_image e.injective.injOn]

theorem shifts_give_factors {k : ℕ} (u : Fin k → ℕ) (hu : Monotone u) :
    ∃ S : Finset ℕ, S.card = k ∧ (∀ x ∈ S, IsComposite x) ∧ shiftProduct u = ∏ x ∈ S, x := by
  let f : Fin k → ℕ := fun i => c (i.val + u i)
  have hf : StrictMono f := by
    intro i j hi
    apply c_strictMono
    have hh := hu hi.le
    exact Nat.add_lt_add_of_lt_of_le hi hh
  let S := Finset.univ.image f
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact c_isComposite _
  · unfold shiftProduct
    rw [Finset.prod_image hf.injective.injOn]

theorem baseline_le_shiftProduct {k : ℕ} (u : Fin k → ℕ) :
    compProd k ≤ shiftProduct u := by
  rw [compProd_eq_fin, shiftProduct]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ =>
    c_strictMono.monotone (Nat.le_add_right _ _))

theorem baseline_le_product {k : ℕ} (S : Finset ℕ) (hs : S.card = k)
    (hc : ∀ x ∈ S, IsComposite x) : compProd k ≤ ∏ x ∈ S, x := by
  obtain ⟨u, _, hu⟩ := represent_by_shifts S hs hc
  exact hu ▸ baseline_le_shiftProduct u

def candidate (k p : ℕ) : Prop :=
  p.Prime ∧ ∃ S : Finset ℕ, S.card = k ∧ (∀ x ∈ S, IsComposite x) ∧
    p = 1 + ∏ x ∈ S, x

theorem candidate_exists (k : ℕ) : {p | candidate k p}.Nonempty := by
  cases k with
  | zero => exact ⟨2, Nat.prime_two, ∅, by simp, by simp, by simp⟩
  | succ k =>
    let P := compProd k
    let M := 2 * P
    have hp : 0 < P := compProd_pos k
    have hM : 0 < M := Nat.mul_pos (by decide) hp
    obtain ⟨p, hpProp, hpgt⟩ :=
      (Nat.infinite_setOfPred_prime_modEq_one hM.ne').exists_notMem_finite
        (Set.finite_le_nat (1 + M * (c k + 1)))
    obtain ⟨pp, hmod⟩ := hpProp
    have hlarge : 1 + M * (c k + 1) < p := by simpa using hpgt
    have hdvd : M ∣ p - 1 :=
      (Nat.modEq_iff_dvd' pp.pos).mp hmod.symm
    obtain ⟨t, ht⟩ := hdvd
    have heq : p = 1 + M * t := by omega
    have hkt : c k + 1 < t := by
      by_contra ht'
      have hm := Nat.mul_le_mul_left M (Nat.le_of_not_gt ht')
      omega
    let f : Fin k → ℕ := fun i => c i
    let L : Finset ℕ := Finset.univ.image f
    have hfin : Function.Injective f :=
      fun x y h => Fin.ext (c_strictMono.injective h)
    have hcard : L.card = k := by
      rw [Finset.card_image_of_injective _ hfin, Finset.card_univ, Fintype.card_fin]
    have hprod : ∏ x ∈ L, x = P := by
      rw [Finset.prod_image hfin.injOn]
      exact (compProd_eq_fin k).symm
    have hnot : 2 * t ∉ L := by
      intro hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      have hh := c_strictMono i.isLt
      change c i = 2 * t at hi
      omega
    refine ⟨p, pp, insert (2 * t) L, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnot, hcard]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact composite_even t (by omega)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact c_isComposite _
    · rw [Finset.prod_insert hnot, hprod, heq]
      dsimp [M]
      ring

theorem a_is_candidate (k : ℕ) : candidate k (a k) :=
  Nat.sInf_mem (candidate_exists k)

theorem a_lower (k : ℕ) : compProd k + 1 ≤ a k := by
  obtain ⟨_, S, hcard, hcomp, heq⟩ := a_is_candidate k
  have := baseline_le_product S hcard hcomp
  omega

theorem minimal_le {k p : ℕ} (hp : candidate k p) : a k ≤ p :=
  Nat.sInf_le hp

private theorem c_real_pos (i : ℕ) : 0 < (c i : ℝ) :=
  Nat.cast_pos.mpr (c_pos i)

private theorem compProd_real_pos (k : ℕ) : 0 < (compProd k : ℝ) :=
  Nat.cast_pos.mpr (compProd_pos k)

private noncomputable def rel {k : ℕ} (u : Fin k → ℕ) (i : Fin k) : ℝ :=
  ((c (i.val + u i) : ℝ) - c i) / c i

private theorem rel_nonneg {k : ℕ} (u : Fin k → ℕ) (i : Fin k) :
    0 ≤ rel u i := by
  apply div_nonneg _ (c_real_pos i).le
  exact sub_nonneg.mpr (Nat.cast_le.mpr (c_strictMono.monotone (Nat.le_add_right _ _)))

private theorem ratio_eq_prod {k : ℕ} (u : Fin k → ℕ) :
    (shiftProduct u : ℝ) / compProd k = ∏ i : Fin k, (1 + rel u i) := by
  rw [shiftProduct, compProd_eq_fin, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold rel
  field_simp [(c_real_pos i).ne']
  ring

private theorem sum_nonneg_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum : 0 ≤ ∑ j ∈ s, f j := Finset.sum_nonneg hfs
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    calc
      1 + (f i + ∑ j ∈ s, f j) ≤ (1 + f i) * (1 + ∑ j ∈ s, f j) := by
        nlinarith [mul_nonneg hfi hsum]
      _ ≤ (1 + f i) * ∏ j ∈ s, (1 + f j) :=
        mul_le_mul_of_nonneg_left (ih hfs) (by linarith)

theorem shift_ratio_lower {k : ℕ} (u : Fin k → ℕ) :
    1 + (shiftCost u : ℝ) / c k ≤ (shiftProduct u : ℝ) / compProd k := by
  have lower (i : Fin k) : (u i : ℝ) / c k ≤ rel u i := by
    have hi : (c i : ℝ) ≤ c k := Nat.cast_le.mpr (c_strictMono.monotone i.isLt.le)
    have hd : (u i : ℝ) ≤ (c (i.val + u i) : ℝ) - c i := by
      have hh : (c i : ℝ) + u i ≤ c (i.val + u i) := by
        exact_mod_cast (c_shift i.val (u i)).1
      linarith
    calc
      (u i : ℝ) / c k ≤ (u i : ℝ) / c i :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (c_real_pos i) hi
      _ ≤ rel u i := div_le_div_of_nonneg_right hd (c_real_pos i).le
  rw [ratio_eq_prod]
  apply le_trans _ (sum_nonneg_le_prod Finset.univ (rel u) (fun i _ => rel_nonneg u i))
  unfold shiftCost
  rw [Nat.cast_sum, Finset.sum_div]
  exact add_le_add_right (Finset.sum_le_sum (fun i _ => lower i)) 1

private theorem lower_index_of_shift {k : ℕ} {u : Fin k → ℕ} (hu : Monotone u)
    {i : Fin k} (hi : 0 < u i) : k - i.val ≤ shiftCost u := by
  rw [← Fin.card_Ici i]
  calc
    (Finset.Ici i).card = ∑ _j ∈ Finset.Ici i, (1 : ℕ) := by simp
    _ ≤ ∑ j ∈ Finset.Ici i, u j := Finset.sum_le_sum (fun j hj =>
      hi.trans_le (hu (Finset.mem_Ici.mp hj)))
    _ ≤ shiftCost u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
      Nat.zero_le _)

theorem shift_ratio_upper {k : ℕ} (u : Fin k → ℕ) (hu : Monotone u) (hs : shiftCost u < k) :
    (shiftProduct u : ℝ) / compProd k ≤
      Real.exp (2 * shiftCost u / ((k : ℝ) - shiftCost u)) := by
  have den : 0 < (k : ℝ) - shiftCost u := sub_pos.mpr (Nat.cast_lt.mpr hs)
  have upper (i : Fin k) : rel u i ≤ 2 * u i / ((k : ℝ) - shiftCost u) := by
    rcases Nat.eq_zero_or_pos (u i) with h | h
    · simp [rel, h]
    · have htail := lower_index_of_shift hu h
      have hden : (k : ℝ) - shiftCost u ≤ c i := by
        have hci : (i.val : ℝ) ≤ c i := Nat.cast_le.mpr (by have := (c_bounds i).1; omega)
        have htail' : (k : ℝ) ≤ i.val + shiftCost u := by
          exact_mod_cast (show k ≤ i.val + shiftCost u by omega)
        linarith
      have hdiff : (c (i.val + u i) : ℝ) - c i ≤ 2 * u i := by
        have hcast : (c (i.val + u i) : ℝ) ≤ c i + 2 * u i := by
          exact_mod_cast (c_shift i.val (u i)).2
        linarith
      calc
        rel u i ≤ 2 * u i / (c i : ℝ) := div_le_div_of_nonneg_right hdiff (c_real_pos i).le
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) den hden
  have hsum : 2 * shiftCost u / ((k : ℝ) - shiftCost u) =
      ∑ i : Fin k, 2 * (u i : ℝ) / ((k : ℝ) - shiftCost u) := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
    congr 2
    exact Nat.cast_sum _ _
  rw [ratio_eq_prod, hsum, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i _
    linarith [rel_nonneg u i]
  · intro i _
    calc
      _ ≤ 2 * (u i : ℝ) / ((k : ℝ) - shiftCost u) + 1 := by linarith [upper i]
      _ ≤ _ := Real.add_one_le_exp _

theorem compProd_tendsto : Tendsto (fun k : ℕ => (compProd k : ℝ)) atTop atTop := by
  apply Filter.tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro k
  apply Nat.cast_le.mpr
  have h : 4 ^ k ≤ compProd k := by
    unfold compProd
    calc
      4 ^ k = ∏ _i ∈ Finset.range k, (4 : ℕ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by decide) (fun i _ => (c_isComposite i).1)
  exact (Nat.lt_pow_self (n := k) (by decide : 1 < 4)).le.trans h

/-- The expected prime near the minimum is equivalent to a prime of sublinear total shift. -/
theorem limit_iff_small_shift :
    (type_of% @OMA.S_oeis_a081545.main) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
        ∃ u : Fin k → ℕ, Monotone u ∧ (shiftProduct u + 1).Prime ∧
          (shiftCost u : ℝ) ≤ ε * k := by
  constructor
  · intro h ε hε
    have hu := (tendsto_order.mp h).2 (1 + ε / 4) (by linarith)
    have h2 : ∀ᶠ k : ℕ in atTop, 2 ≤ k := eventually_atTop.2 ⟨2, fun _ h => h⟩
    filter_upwards [hu, h2] with k hk hkn
    obtain ⟨hp, S, hcard, hcomp, heq⟩ := a_is_candidate k
    obtain ⟨u, hmono, hu⟩ := represent_by_shifts S hcard hcomp
    have he : a k = shiftProduct u + 1 := by rw [heq, hu, Nat.add_comm]
    have hpu : (shiftProduct u + 1).Prime := he ▸ hp
    have hle : (shiftProduct u : ℝ) / compProd k ≤ (a k : ℝ) / compProd k := by
      apply div_le_div_of_nonneg_right _ (compProd_real_pos k).le
      exact_mod_cast (show shiftProduct u ≤ a k by omega)
    have hsmall : (shiftCost u : ℝ) / c k < ε / 4 := by
      have hh := (shift_ratio_lower u).trans hle
      linarith
    have hcost : (shiftCost u : ℝ) < ε / 4 * c k :=
      (div_lt_iff₀ (c_real_pos k)).mp hsmall
    have hc : (c k : ℝ) ≤ 4 * k := by
      have hb := (c_bounds k).2
      exact_mod_cast (show c k ≤ 4 * k by omega)
    have hcost' : ε / 4 * c k ≤ ε * k := by
      have hh := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ ε / 4)
      linarith
    exact ⟨u, hmono, hpu, (hcost.trans_le hcost').le⟩
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro b hb
      filter_upwards [] with k
      have hle : (compProd k : ℝ) ≤ a k := by
        exact_mod_cast ((Nat.le_succ (compProd k)).trans (a_lower k))
      have hd : (1 : ℝ) ≤ (a k : ℝ) / compProd k :=
        (le_div_iff₀ (compProd_real_pos k)).mpr (by simpa using hle)
      exact hb.trans_le hd
    · intro b hb
      let e := (b + 1) / 2
      let M := Real.log e
      let ε := min (1 / 2 : ℝ) (M / 8)
      have he : 1 < e := by dsimp [e]; linarith
      have heb : e < b := by dsimp [e]; linarith
      have hm : 0 < M := Real.log_pos he
      have hε : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε₁ : ε ≤ 1 / 2 := min_le_left _ _
      have hε₂ : ε ≤ M / 8 := min_le_right _ _
      have hk1 : ∀ᶠ k : ℕ in atTop, 1 ≤ k := eventually_atTop.2 ⟨1, fun _ h => h⟩
      have ht : Tendsto (fun k : ℕ => 1 / (compProd k : ℝ)) atTop (nhds 0) := by
        rw [show (fun k : ℕ => 1 / (compProd k : ℝ)) =
          ((fun r : ℝ => r⁻¹) ∘ fun k : ℕ => (compProd k : ℝ)) by
          funext k
          exact one_div _]
        exact tendsto_inv_atTop_zero.comp compProd_tendsto
      have htail := (tendsto_order.mp ht).2 (b - e) (sub_pos.mpr heb)
      filter_upwards [h ε hε, hk1, htail] with k huse hk1 htail
      obtain ⟨u, hmono, hu, huC⟩ := huse
      have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hts : (shiftCost u : ℝ) ≤ (k : ℝ) / 2 := by
        have hle := mul_le_mul_of_nonneg_right hε₁ hk.le
        linarith
      have hpos : 0 < (k : ℝ) - shiftCost u := by linarith
      have hs : shiftCost u < k := by exact_mod_cast (sub_pos.mp hpos)
      have hn : (shiftCost u : ℝ) ≤ (M / 8) * (k : ℝ) :=
        huC.trans (mul_le_mul_of_nonneg_right hε₂ hk.le)
      have hle : 2 * (shiftCost u : ℝ) / ((k : ℝ) - shiftCost u) ≤ M := by
        apply (div_le_iff₀ hpos).mpr
        have hmul := mul_le_mul_of_nonneg_left hts hm.le
        nlinarith
      have hR : (shiftProduct u : ℝ) / compProd k ≤ e := by
        have hh := (shift_ratio_upper u hmono hs).trans (Real.exp_le_exp.mpr hle)
        rwa [Real.exp_log (lt_trans zero_lt_one he)] at hh
      obtain ⟨S, hcard, hcomp, hprod⟩ := shifts_give_factors u hmono
      have hp : candidate k (shiftProduct u + 1) := ⟨hu, S, hcard, hcomp, by
        rw [hprod, Nat.add_comm]⟩
      have hl : (a k : ℝ) / compProd k ≤ ((shiftProduct u : ℝ) + 1) / compProd k := by
        apply div_le_div_of_nonneg_right _ (compProd_real_pos k).le
        exact_mod_cast minimal_le hp
      rw [add_div] at hl
      linarith

/-- A positive shift at position i forces every later position to have positive shift. -/
theorem early_indices_fixed {k : ℕ} {u : Fin k → ℕ} (hu : Monotone u) (i : Fin k)
    (hi : i.val + shiftCost u < k) : u i = 0 := by
  by_contra hn
  have := lower_index_of_shift hu (Nat.pos_of_ne_zero hn)
  omega

/-- Count the chosen composite ranks that are outside the first k ranks. -/
def replacementCount {k : ℕ} (u : Fin k → ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => k ≤ i.val + u i)).card

theorem replacement_sq_le_cost {k : ℕ} (u : Fin k → ℕ) (hu : Monotone u) :
    replacementCount u ^ 2 ≤ shiftCost u := by
  let T := Finset.univ.filter (fun i : Fin k => k ≤ i.val + u i)
  by_cases hn : T.Nonempty
  · let i := T.min' hn
    have him : i ∈ T := Finset.min'_mem T hn
    have hi : k ≤ i.val + u i := (Finset.mem_filter.mp him).2
    have hT : T = Finset.Ici i := by
      ext j
      constructor
      · intro hj
        exact Finset.mem_Ici.mpr (Finset.min'_le T j hj)
      · intro hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hji := Finset.mem_Ici.mp hj
        have hh := hu hji
        change i.val ≤ j.val at hji
        omega
    let r := k - i.val
    have hr : r = T.card := by
      rw [hT, Fin.card_Ici]
    have hcost : r * r ≤ shiftCost u := by
      calc
        r * r = ∑ _j ∈ T, r := by
          simp [Finset.sum_const, ← hr]
        _ ≤ ∑ j ∈ T, u j := Finset.sum_le_sum (fun j hj => by
          rw [hT] at hj
          have hh := hu (Finset.mem_Ici.mp hj)
          dsimp [r]
          omega)
        _ ≤ shiftCost u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.zero_le _)
    change T.card ^ 2 ≤ shiftCost u
    rw [← hr, pow_two]
    exact hcost
  · have hT : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    change T.card ^ 2 ≤ _
    simp [hT]

theorem limit_forces_divisibility (h : type_of% @OMA.S_oeis_a081545.main) {b : ℕ}
    (hb : 0 < b) : ∀ᶠ k : ℕ in atTop, b ∣ a k - 1 := by
  let j := Nat.count IsComposite (4 * b)
  have hc : IsComposite (4 * b) := by
    have he : 4 * b = 2 * (2 * b) := by ring
    rw [he]
    exact composite_even _ (by omega)
  have hj : c j = 4 * b := Nat.nth_count hc
  have hlarge : ∀ᶠ k : ℕ in atTop, 2 * (j + 1) ≤ k :=
    eventually_atTop.2 ⟨2 * (j + 1), fun _ h => h⟩
  have hnear := (tendsto_order.mp h).2 (1 + 1 / 8) (by norm_num)
  filter_upwards [hlarge, hnear] with k hk hnear
  obtain ⟨_, S, hcard, hcomp, ha⟩ := a_is_candidate k
  obtain ⟨u, hmono, hu⟩ := represent_by_shifts S hcard hcomp
  have hae : a k = shiftProduct u + 1 := by rw [ha, hu, Nat.add_comm]
  have hP : (shiftProduct u : ℝ) / compProd k ≤ (a k : ℝ) / compProd k :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show shiftProduct u ≤ a k by omega))
      (compProd_real_pos k).le
  have hsmall : (shiftCost u : ℝ) / c k < 1 / 8 := by
    have hu := (shift_ratio_lower u).trans hP
    linarith
  have hs : (shiftCost u : ℝ) < 1 / 8 * c k :=
    (div_lt_iff₀ (c_real_pos k)).mp hsmall
  have hck : (c k : ℝ) ≤ 4 * k := by
    have := (c_bounds k).2
    exact_mod_cast (show c k ≤ 4 * k by omega)
  have hs' : 2 * shiftCost u < k := by
    have he : 2 * (shiftCost u : ℝ) < k := by linarith
    exact_mod_cast he
  let i : Fin k := ⟨j, by omega⟩
  have hzero : u i = 0 := early_indices_fixed hmono i (show j + shiftCost u < k by omega)
  have hd : c (i.val + u i) ∣ shiftProduct u :=
    Finset.dvd_prod_of_mem (fun z : Fin k => c (z.val + u z)) (Finset.mem_univ i)
  rw [hzero, Nat.add_zero] at hd
  change c j ∣ shiftProduct u at hd
  have he : a k - 1 = shiftProduct u := by omega
  rw [he]
  exact ((show b ∣ 4 * b from dvd_mul_left b 4).trans (hj ▸ hd))

end OMA.CompositePrimeProducts

#print axioms OMA.CompositePrimeProducts.a_is_candidate
#print axioms OMA.CompositePrimeProducts.represent_by_shifts
#print axioms OMA.CompositePrimeProducts.a_lower

#print axioms OMA.CompositePrimeProducts.shift_ratio_lower
#print axioms OMA.CompositePrimeProducts.shift_ratio_upper

#print axioms OMA.CompositePrimeProducts.limit_iff_small_shift

#print axioms OMA.CompositePrimeProducts.replacement_sq_le_cost
#print axioms OMA.CompositePrimeProducts.limit_forces_divisibility
