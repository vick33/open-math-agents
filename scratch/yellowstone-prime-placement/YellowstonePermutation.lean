import OMAStatements.S_oeis_a251239

/-!
Reusable results for the registered Yellowstone recurrence.
The permutation argument follows Applegate, Havermann, Selcoe, Shevelev, Sloane,
and Zumkeller (2015), Theorem 1.
-/

namespace OMA.Yellowstone
open S_oeis_a251239

private theorem row_succ (n : ℕ) : rowList (n + 1) = rowList n ++ [next (rowList n)] := rfl

theorem row_length (n : ℕ) : (rowList n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [row_succ, List.length_append, ih]; simp

private theorem row_get_mono {n k i : ℕ} (hnk : n ≤ k) (hi : i < n + 3) :
    (rowList k).getD i 0 = (rowList n).getD i 0 := by
  induction k, hnk using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
    rw [row_succ, List.getD_append, ih]
    simpa [row_length] using (show i < k + 3 by omega)

noncomputable def y (n : ℕ) : ℕ := (rowList n).getD n 0

theorem row_get {n i : ℕ} (hi : i < n + 3) : (rowList n).getD i 0 = y i := by
  unfold y
  rcases le_total i n with h | h
  · exact row_get_mono h (by omega)
  · exact (row_get_mono h hi).symm

theorem Y_eq_y (n : ℕ) : Y (n + 1) = y n := by
  unfold Y
  rw [Nat.add_sub_cancel]
  exact row_get (by omega)

theorem y_zero : y 0 = 1 := rfl

theorem y_one : y 1 = 2 := by
  rw [← row_get (n := 0) (by decide : 1 < 0 + 3)]
  rfl

theorem y_two : y 2 = 3 := by
  rw [← row_get (n := 0) (by decide : 2 < 0 + 3)]
  rfl

theorem y_next (n : ℕ) : y (n + 3) = next (rowList n) := by
  rw [← row_get (n := n + 1) (by omega : n + 3 < n + 1 + 3), row_succ]
  unfold List.getD
  rw [List.getElem?_append_right (by rw [row_length]), row_length, Nat.sub_self]
  rfl

private theorem row_last (n : ℕ) : (rowList n).getLastD 0 = y (n + 2) := by
  cases n with
  | zero => exact y_two.symm
  | succ n =>
    rw [row_succ, List.getLastD_concat, show n + 1 + 2 = n + 3 by omega, y_next]

private theorem row_prev (n : ℕ) : (rowList n).dropLast.getLastD 0 = y (n + 1) := by
  cases n with
  | zero => exact y_one.symm
  | succ n => rw [row_succ, List.dropLast_concat, row_last, show n + 1 + 1 = n + 2 by omega]

theorem row_mem {n x : ℕ} : x ∈ rowList n ↔ ∃ i < n + 3, y i = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, he⟩
    have hi' : i < n + 3 := by simpa [row_length] using hi
    have hg := List.getD_eq_getElem (rowList n) 0 hi
    exact ⟨i, hi', (row_get hi').symm.trans (hg.trans he)⟩
  · rintro ⟨i, hi, he⟩
    have hi' : i < (rowList n).length := by simpa [row_length] using hi
    have hg := List.getD_eq_getElem (rowList n) 0 hi'
    exact ⟨i, hi', hg.symm.trans ((row_get hi).trans he)⟩

private def Cand (n x : ℕ) : Prop :=
  x ∉ rowList n ∧ Nat.Coprime (y (n + 2)) x ∧ 1 < (y (n + 1)).gcd x

private theorem next_eq_sInf (n : ℕ) : next (rowList n) = sInf {x | Cand n x} := by
  unfold next Cand Nat.Coprime
  rw [row_last, row_prev]

private theorem cand_nonempty {n : ℕ} (ha : 1 < y (n + 1)) (hb : 1 < y (n + 2))
    (hc : Nat.Coprime (y (n + 1)) (y (n + 2))) : {x | Cand n x}.Nonempty := by
  let L := rowList n
  let r := (y (n + 1)).minFac
  have hr : r.Prime := Nat.minFac_prime ha.ne'
  have hrd : r ∣ y (n + 1) := Nat.minFac_dvd _
  have hbL : y (n + 2) ∈ L := row_mem.mpr ⟨n + 2, by omega, rfl⟩
  have hsum : ∀ x ∈ L, x ≤ L.sum := fun x hx => List.le_sum_of_mem hx
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (L.sum + 1)
  have hqb : ¬ q ∣ y (n + 2) := by
    intro hd
    have := Nat.le_of_dvd (by omega : 0 < y (n + 2)) hd
    have := hsum _ hbL
    omega
  have hqr : q ≤ r * q := Nat.le_mul_of_pos_left _ hr.pos
  have hun : r * q ∉ L := by
    intro hm
    have := hsum _ hm
    omega
  have rc : (y (n + 2)).Coprime r := hc.symm.coprime_dvd_right hrd
  have qc : (y (n + 2)).Coprime q := (hq.coprime_iff_not_dvd.mpr hqb).symm
  have hrg : r ∣ (y (n + 1)).gcd (r * q) := Nat.dvd_gcd hrd (dvd_mul_right r q)
  have hg : 0 < (y (n + 1)).gcd (r * q) := Nat.gcd_pos_of_pos_left _ (by omega)
  exact ⟨r * q, hun, rc.mul_right qc, hr.one_lt.trans_le (Nat.le_of_dvd hg hrg)⟩

private theorem cand_gt_one {n x : ℕ} (hb : 1 < y (n + 2)) (h : Cand n x) : 1 < x := by
  have h1 : x ≠ 1 := by
    rintro rfl
    simpa using h.2.2
  have h0 : x ≠ 0 := by
    rintro rfl
    have hc := h.2.1
    change (y (n + 2)).gcd 0 = 1 at hc
    have e : y (n + 2) = 1 := by simpa using hc
    omega
  omega

private theorem adjacent_state (n : ℕ) :
    1 < y (n + 1) ∧ 1 < y (n + 2) ∧ (y (n + 1)).Coprime (y (n + 2)) := by
  induction n with
  | zero => rw [y_one, y_two]; decide
  | succ n ih =>
    obtain ⟨ha, hb, hc⟩ := ih
    have hd := Nat.sInf_mem (cand_nonempty ha hb hc)
    change Cand n (sInf {x | Cand n x}) at hd
    rw [← next_eq_sInf, ← y_next] at hd
    change 1 < y (n + 2) ∧ 1 < y (n + 3) ∧ (y (n + 2)).Coprime (y (n + 3))
    exact ⟨hb, cand_gt_one hb hd, hd.2.1⟩

private theorem next_valid (n : ℕ) : Cand n (y (n + 3)) := by
  obtain ⟨ha, hb, hc⟩ := adjacent_state n
  rw [y_next, next_eq_sInf]
  exact Nat.sInf_mem (cand_nonempty ha hb hc)

theorem next_minimal {n x : ℕ} (hx : Cand n x) : y (n + 3) ≤ x := by
  rw [y_next, next_eq_sInf]
  exact Nat.sInf_le hx

theorem y_gt_one {n : ℕ} (hn : 0 < n) : 1 < y n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (adjacent_state k).1

theorem y_pos (n : ℕ) : 0 < y n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [y_zero]
  · have := y_gt_one hn
    omega

theorem y_coprime_succ (n : ℕ) : (y n).Coprime (y (n + 1)) := by
  by_cases h : 2 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact (next_valid k).2.1
  · interval_cases n <;> simp [y_zero, y_one, y_two, Nat.Coprime]

theorem y_injective : Function.Injective y := by
  have hlt : ∀ i j : ℕ, i < j → y i ≠ y j := by
    intro i j hij he
    by_cases hj : 3 ≤ j
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
      exact (next_valid n).1 (row_mem.mpr ⟨i, hij, he⟩)
    · interval_cases j <;> interval_cases i <;> simp_all [y_zero, y_one, y_two]
  intro i j he
  rcases lt_trichotomy i j with hi | h | hj
  · exact (hlt i j hi he).elim
  · exact h
  · exact (hlt j i hj he.symm).elim

theorem Y_injective_positive {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : Y i = Y j) : i = j := by
  obtain ⟨u, rfl⟩ : ∃ u, i = u + 1 := ⟨i - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, j = v + 1 := ⟨j - 1, by omega⟩
  rw [Y_eq_y, Y_eq_y] at h
  rw [y_injective h]

theorem y_eventually_gt (B : ℕ) : ∃ N, ∀ n ≥ N, B < y n := by
  have hf : {n | y n ≤ B}.Finite := (Set.finite_le_nat B).preimage y_injective.injOn
  obtain ⟨N, hN⟩ := hf.exists_le
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra hb
  have := hN n (show n ∈ {n | y n ≤ B} from Nat.le_of_not_gt hb)
  omega

private theorem factor_candidate {n q b : ℕ} (hq : q.Prime) (hd : q ∣ y (n + 1))
    (fresh : ∀ i < n + 3, ¬ b ∣ y i) (hc : (y (n + 2)).Coprime b) :
    Cand n (q * b) := by
  have hqr : (y (n + 2)).Coprime q := (y_coprime_succ (n + 1)).symm.coprime_dvd_right hd
  refine ⟨?_, hqr.mul_right hc, ?_⟩
  · intro hm
    obtain ⟨i, hi, he⟩ := row_mem.mp hm
    exact fresh i hi (he ▸ (dvd_mul_left b q))
  · have hg := Nat.dvd_gcd hd (dvd_mul_right q b)
    have hpos := Nat.gcd_pos_of_pos_left (q * b) (y_pos (n + 1))
    exact hq.one_lt.trans_le (Nat.le_of_dvd hpos hg)

private theorem fresh_prime_candidate {n q p : ℕ} (hq : q.Prime) (hd : q ∣ y (n + 1))
    (hp : p.Prime) (fresh : ∀ i < n + 3, ¬ p ∣ y i) :
    Cand n (q * p) :=
  factor_candidate hq hd fresh (hp.coprime_iff_not_dvd.mpr (fresh (n + 2) (by omega))).symm

theorem fresh_prime_normal_form {n p : ℕ} (hp : p.Prime) (pd : p ∣ y (n + 3))
    (fresh : ∀ i < n + 3, ¬ p ∣ y i) :
    y (n + 3) = (y (n + 1)).minFac * p := by
  let g := (y (n + 1)).gcd (y (n + 3))
  let r := g.minFac
  let q := (y (n + 1)).minFac
  have hg : 1 < g := (next_valid n).2.2
  have hr : r.Prime := Nat.minFac_prime hg.ne'
  have hrd : r ∣ y (n + 1) := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
  have hry : r ∣ y (n + 3) := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
  have hpr : p.Coprime r := hp.coprime_iff_not_dvd.mpr
    (fun h => fresh (n + 1) (by omega) (h.trans hrd))
  have hq : q.Prime := Nat.minFac_prime (y_gt_one (n := n + 1) (by omega)).ne'
  have hqd : q ∣ y (n + 1) := Nat.minFac_dvd _
  have hpq : q ≤ r := Nat.minFac_le_of_dvd hr.two_le hrd
  have hprod : r * p ∣ y (n + 3) := hpr.symm.mul_dvd_of_dvd_of_dvd hry pd
  exact le_antisymm (next_minimal (fresh_prime_candidate hq hqd hp fresh))
    ((Nat.mul_le_mul_right p hpq).trans (Nat.le_of_dvd (y_pos _) hprod))

theorem unbounded_prime_factors (P : ℕ) :
    ∃ p n : ℕ, P ≤ p ∧ p.Prime ∧ p ∣ y n := by
  classical
  by_contra R
  push Not at R
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes P
  obtain ⟨N, hN⟩ := y_eventually_gt (p * p)
  let q := (y (N + 1)).minFac
  have hq : q.Prime := Nat.minFac_prime (y_gt_one (n := N + 1) (by omega)).ne'
  have hqd : q ∣ y (N + 1) := Nat.minFac_dvd _
  have hql : q ≤ p := by
    by_contra h
    exact R q (N + 1) (by omega) hq hqd
  have hprod := next_minimal (n := N) (fresh_prime_candidate hq hqd hp
    (fun i _ => R p i hpge hp))
  have hle : q * p ≤ p * p := Nat.mul_le_mul_right p hql
  exact (not_lt_of_ge (hprod.trans hle)) (hN (N + 3) (by omega))

theorem prime_introduced_before {p q j : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hqd : q ∣ y j) (fresh : ∀ i < j, ¬ q ∣ y i) : ∃ i < j, p ∣ y i := by
  classical
  by_cases hj : 3 ≤ j
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
    by_contra hm
    push Not at hm
    let r := (y (n + 1)).minFac
    have hr : r.Prime := Nat.minFac_prime (y_gt_one (n := n + 1) (by omega)).ne'
    have hrd : r ∣ y (n + 1) := Nat.minFac_dvd _
    have hl := next_minimal (fresh_prime_candidate (n := n) hr hrd hp hm)
    rw [fresh_prime_normal_form hq hqd fresh] at hl
    exact (not_lt_of_ge hl) (Nat.mul_lt_mul_of_pos_left hpq hr.pos)
  · interval_cases j
    · exact (hq.not_dvd_one (y_zero ▸ hqd)).elim
    · have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (y_one ▸ hqd)
      have := hp.two_le
      omega
    · have hq3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (y_two ▸ hqd)
      have hp2 : p = 2 := by have := hp.two_le; omega
      exact ⟨1, by decide, by simp [hp2, y_one]⟩

theorem prime_has_multiple {p : ℕ} (hp : p.Prime) : ∃ n, p ∣ y n := by
  classical
  obtain ⟨q, m, hpq, hq, hd⟩ := unbounded_prime_factors (p + 1)
  have ex : ∃ i, q ∣ y i := ⟨m, hd⟩
  obtain ⟨i, _, hi⟩ := prime_introduced_before hp hq hpq (Nat.find_spec ex)
    (fun n hn => Nat.find_min ex hn)
  exact ⟨i, hi⟩

theorem prime_divides_arbitrarily_late {p : ℕ} (hp : p.Prime) (B : ℕ) :
    ∃ n, B < n ∧ p ∣ y n := by
  classical
  by_contra ht
  push Not at ht
  let C := (Finset.range (B + 3)).sup y
  have hc : ∀ i < B + 3, y i ≤ C :=
    fun i hi => Finset.le_sup (Finset.mem_range.mpr hi)
  let A := p ^ C
  have ha : C < A := Nat.lt_pow_self hp.one_lt
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (A + 1)
  have ex := prime_has_multiple hq
  let j := Nat.find ex
  have hqd : q ∣ y j := Nat.find_spec ex
  have hj : B + 3 ≤ j := by
    by_contra h
    have := Nat.le_of_dvd (y_pos j) hqd
    have := hc j (by omega)
    omega
  obtain ⟨n, hn⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
  have hnB : B ≤ n := by omega
  have hqNew : ∀ i < n + 3, ¬ q ∣ y i := fun i hi => Nat.find_min ex (by omega)
  rw [hn] at hqd
  let r := (y (n + 1)).minFac
  have hr : r.Prime := Nat.minFac_prime (y_gt_one (n := n + 1) (by omega)).ne'
  have hrd : r ∣ y (n + 1) := Nat.minFac_dvd _
  have hnew : ∀ i < n + 3, ¬ A ∣ y i := by
    intro i _ hdiv
    by_cases hi : B < i
    · have hCpos : 0 < C := (y_pos 0).trans_le (hc 0 (by omega))
      have hpp : p ∣ A := dvd_pow_self p (by omega : C ≠ 0)
      exact ht i hi (hpp.trans hdiv)
    · have := Nat.le_of_dvd (y_pos i) hdiv
      have := hc i (by omega)
      omega
  have hcop : (y (n + 2)).Coprime A :=
    hp.coprime_pow_of_not_dvd (ht (n + 2) (by omega))
  have hl := next_minimal (factor_candidate hr hrd hnew hcop)
  rw [fresh_prime_normal_form hq hqd hqNew] at hl
  exact (not_lt_of_ge hl) (Nat.mul_lt_mul_of_pos_left (by omega : A < q) hr.pos)

theorem every_prime_occurs {p : ℕ} (hp : p.Prime) : ∃ i, y i = p := by
  classical
  by_contra h
  push Not at h
  obtain ⟨N, hN⟩ := y_eventually_gt p
  obtain ⟨i, hi, hd⟩ := prime_divides_arbitrarily_late hp (N + 1)
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have hc : (y (n + 2)).Coprime p := (y_coprime_succ (n + 1)).symm.coprime_dvd_right hd
  have hgd := Nat.dvd_gcd hd (dvd_refl p)
  have hpos := Nat.gcd_pos_of_pos_left p (y_pos (n + 1))
  have hun : p ∉ rowList n := fun hm => by
    obtain ⟨j, _, hj⟩ := row_mem.mp hm
    exact h j hj
  have hle := next_minimal (n := n) (x := p)
    ⟨hun, hc, hp.one_lt.trans_le (Nat.le_of_dvd hpos hgd)⟩
  exact (not_lt_of_ge hle) (hN (n + 3) (by omega))

theorem y_surjective_pos {m : ℕ} (hm : 0 < m) : ∃ n, y n = m := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · exact ⟨0, y_zero.trans h1.symm⟩
    by_contra absent
    push Not at absent
    have smaller : ∀ x : ℕ, 0 < x → x < m → ∃ n, y n = x := fun x hx hx' => ih x hx' hx
    let firstAt := fun x => if h : 0 < x ∧ x < m then Nat.find (smaller x h.1 h.2) else 0
    let B := (Finset.Ioo 0 m).sup firstAt
    have hB : ∀ x : ℕ, 0 < x → x < m → ∃ n ≤ B, y n = x := by
      intro x hx hm'
      have hmem : x ∈ Finset.Ioo 0 m := Finset.mem_Ioo.mpr ⟨hx, hm'⟩
      have hle : (if h : 0 < x ∧ x < m then Nat.find (smaller x h.1 h.2) else 0) ≤ B :=
        Finset.le_sup (f := firstAt) hmem
      rw [dif_pos ⟨hx, hm'⟩] at hle
      exact ⟨_, hle, Nat.find_spec (smaller x hx hm')⟩
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨i, hi, hpi⟩ := prime_divides_arbitrarily_late hp (B + 1)
    have hstart : 1 < (y i).gcd m := hp.one_lt.trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left m (y_pos i)) (Nat.dvd_gcd hpi hpd))
    have continuous : ∀ j, i ≤ j → 1 < (y j).gcd m := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact hstart
      | succ j hj hgood =>
        by_contra hnext
        have hcop : (y (j + 1)).Coprime m := by
          change (y (j + 1)).gcd m = 1
          have hp := Nat.gcd_pos_of_pos_left m (y_pos (j + 1))
          omega
        obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
        have hun : m ∉ rowList t := by
          intro h
          obtain ⟨k, _, hk⟩ := row_mem.mp h
          exact absent k hk
        have hle := next_minimal (n := t) (x := m) ⟨hun, hcop, hgood⟩
        have hy : y (t + 3) < m := lt_of_le_of_ne hle (absent _)
        obtain ⟨u, hu, he⟩ := hB _ (y_pos _) hy
        exact (next_valid t).1 (row_mem.mpr ⟨u, by omega, he⟩)
    let Q := (Finset.range (i + 1)).sup y
    obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (Q + m + 1)
    obtain ⟨j, he⟩ := every_prime_occurs hq
    have hij : i ≤ j := by
      by_contra h
      have hh : y j ≤ Q := Finset.le_sup (Finset.mem_range.mpr (by omega))
      omega
    have hg := continuous j hij
    rw [he] at hg
    have hqd : ¬ q ∣ m := by
      intro hd
      have := Nat.le_of_dvd hm hd
      omega
    have hg1 := (hq.coprime_iff_not_dvd.mpr hqd).gcd_eq_one
    omega

theorem Y_surjective_positive {m : ℕ} (hm : 0 < m) : ∃ n, 0 < n ∧ Y n = m := by
  obtain ⟨i, hi⟩ := y_surjective_pos hm
  exact ⟨i + 1, by omega, (Y_eq_y i).trans hi⟩

theorem registered_positive_permutation :
    ∃ e : {n : ℕ // 0 < n} ≃ {n : ℕ // 0 < n}, ∀ n, (e n : ℕ) = Y n := by
  let f : {n : ℕ // 0 < n} → {n : ℕ // 0 < n} := fun n =>
    ⟨Y n, by
      obtain ⟨k, hk⟩ : ∃ k, (n : ℕ) = k + 1 := ⟨(n : ℕ) - 1, by have := n.2; omega⟩
      rw [hk, Y_eq_y]
      exact y_pos k⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (Y_injective_positive a.2 b.2 (congrArg Subtype.val h))
    · intro b
      obtain ⟨a, ha, h⟩ := Y_surjective_positive b.2
      exact ⟨⟨a, ha⟩, Subtype.ext h⟩
  exact ⟨Equiv.ofBijective f bij, fun _ => rfl⟩

theorem first_at {p j : ℕ} (hit : p ∣ y j) (early : ∀ i < j, ¬ p ∣ y i) :
    first p = j + 1 := by
  let S := {i : ℕ | 1 ≤ i ∧ p ∣ Y i}
  have hjS : j + 1 ∈ S := ⟨by omega, by rw [Y_eq_y]; exact hit⟩
  have hle : first p ≤ j + 1 := Nat.sInf_le hjS
  have hmem : first p ∈ S := Nat.sInf_mem ⟨_, hjS⟩
  have hp0 : 1 ≤ first p := hmem.1
  obtain ⟨u, hu⟩ : ∃ u, first p = u + 1 := ⟨first p - 1, by omega⟩
  have hd : p ∣ Y (u + 1) := hu ▸ hmem.2
  rw [Y_eq_y] at hd
  by_contra hn
  have : u < j := by omega
  exact early u this hd

theorem exists_first {p : ℕ} (hp : p.Prime) :
    ∃ j, first p = j + 1 ∧ p ∣ y j ∧ ∀ i < j, ¬ p ∣ y i := by
  classical
  have ex := prime_has_multiple hp
  let j := Nat.find ex
  have ht : p ∣ y j := Nat.find_spec ex
  have hn : ∀ i < j, ¬ p ∣ y i := fun i hi => Nat.find_min ex hi
  exact ⟨j, first_at ht hn, ht, hn⟩

theorem first_strictMono_on_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    first p < first q := by
  obtain ⟨j, hqj, hd, hn⟩ := exists_first hq
  obtain ⟨i, hip, hpi⟩ := prime_introduced_before hp hq h hd hn
  have hm : first p ≤ i + 1 := Nat.sInf_le (s := {m | 1 ≤ m ∧ p ∣ Y m})
    ⟨by omega, by rwa [Y_eq_y]⟩
  omega

private theorem first_after_seed {p j : ℕ} (h : 3 < p) (hd : p ∣ y j) : 3 ≤ j := by
  by_contra hj
  have hle := Nat.le_of_dvd (y_pos j) hd
  interval_cases j <;> simp [y_zero, y_one, y_two] at hle <;> omega

theorem first_implies_semiprime {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    ∃ n : ℕ, first p = n + 4 ∧ Y (n + 4) = (Y (n + 2)).minFac * p := by
  obtain ⟨j, hj, hd, hf⟩ := exists_first hp
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by have := first_after_seed h hd; omega⟩
  exact ⟨n, hj, by
    rw [show n + 4 = n + 3 + 1 by omega, Y_eq_y, Y_eq_y]
    exact fresh_prime_normal_form hp hd hf⟩

/-- After a first prime hit, the prime itself is an admissible term two places later. -/
private theorem post_first_prime_candidate {p n : ℕ} (hp : p.Prime)
    (hd : p ∣ y (n + 3)) (hf : ∀ i < n + 3, ¬ p ∣ y i) :
    Cand (n + 2) p := by
  have hc : (y (n + 4)).Coprime p := (y_coprime_succ (n + 3)).symm.coprime_dvd_right hd
  have hpow : y (n + 3) ≠ p := by
    rw [fresh_prime_normal_form hp hd hf]
    have hq : 1 < (y (n + 1)).minFac :=
      (Nat.minFac_prime (y_gt_one (n := n + 1) (by omega)).ne').one_lt
    exact (lt_mul_of_one_lt_left hp.pos hq).ne'
  have hun : p ∉ rowList (n + 2) := by
    intro hm
    obtain ⟨j, hj, he⟩ := row_mem.mp hm
    by_cases hjt : j < n + 3
    · exact hf j hjt (he ▸ dvd_rfl)
    · have hje : j = n + 3 ∨ j = n + 4 := by omega
      rcases hje with rfl | rfl
      · exact hpow he
      · have : p.Coprime p := he ▸ hc
        have hself : p.gcd p = 1 := this
        exact hp.ne_one (by simpa using hself)
  have hg : (y (n + 3)).gcd p = p := Nat.gcd_eq_right hd
  exact ⟨hun, hc, by change 1 < (y (n + 3)).gcd p; rw [hg]; exact hp.one_lt⟩

private theorem post_first_prime_small_candidate {p n x : ℕ} (hp : p.Prime)
    (hd : p ∣ y (n + 3)) (hf : ∀ i < n + 3, ¬ p ∣ y i) (hx : x < p) :
    Cand (n + 2) x ↔
      x ∉ rowList (n + 2) ∧ (y (n + 4)).Coprime x ∧ (y (n + 1)).minFac ∣ x := by
  let q := (y (n + 1)).minFac
  have hq : q.Prime := Nat.minFac_prime (y_gt_one (n := n + 1) (by omega)).ne'
  have he := fresh_prime_normal_form hp hd hf
  change (x ∉ rowList (n + 2) ∧ (y (n + 4)).Coprime x ∧ 1 < (y (n + 3)).gcd x) ↔ _
  refine and_congr_right (fun _ => and_congr_right (fun hc => ?_))
  constructor
  · intro hg
    let r := ((y (n + 3)).gcd x).minFac
    have hr : r.Prime := Nat.minFac_prime hg.ne'
    have hrd := Nat.minFac_dvd ((y (n + 3)).gcd x)
    have hrl : r ∣ y (n + 3) := hrd.trans (Nat.gcd_dvd_left _ _)
    have hrr : r ∣ x := hrd.trans (Nat.gcd_dvd_right _ _)
    have hdiv := hr.dvd_mul.mp (he ▸ hrl)
    rcases hdiv with h | h
    · have eq := (Nat.prime_dvd_prime_iff_eq hr hq).mp h
      change q ∣ x
      exact eq ▸ hrr
    · have eq := (Nat.prime_dvd_prime_iff_eq hr hp).mp h
      have hpos : 0 < x := by
        by_contra h0
        obtain rfl : x = 0 := by omega
        have h1 : (y (n + 4)).gcd 0 = 1 := hc
        have hy : 1 < y (n + 4) := y_gt_one (by omega)
        simp at h1
        omega
      exact (not_lt_of_ge (Nat.le_of_dvd hpos (eq ▸ hrr)) hx).elim
  · intro h
    have hqd : q ∣ y (n + 3) := he ▸ dvd_mul_right q p
    have hqg := Nat.dvd_gcd hqd h
    have hpos := Nat.gcd_pos_of_pos_left x (y_pos (n + 3))
    exact hq.one_lt.trans_le (Nat.le_of_dvd hpos hqg)

theorem post_first_prime_iff {p n : ℕ} (hp : p.Prime)
    (hd : p ∣ y (n + 3)) (hf : ∀ i < n + 3, ¬ p ∣ y i) :
    y (n + 5) = p ↔
      ∀ x < p, (y (n + 1)).minFac ∣ x →
        x ∈ rowList (n + 2) ∨ ¬ (y (n + 4)).Coprime x := by
  classical
  have hpC := post_first_prime_candidate hp hd hf
  have hle : y (n + 5) ≤ p := next_minimal hpC
  constructor
  · intro hy x hx hqx
    by_contra h
    push Not at h
    have hxC := (post_first_prime_small_candidate hp hd hf hx).mpr ⟨h.1, h.2, hqx⟩
    have hle' : y (n + 5) ≤ x := next_minimal hxC
    omega
  · intro h
    by_contra hne
    have hx : y (n + 5) < p := by omega
    have hxC : Cand (n + 2) (y (n + 5)) := next_valid (n + 2)
    obtain ⟨hun, hcop, hq⟩ := (post_first_prime_small_candidate hp hd hf hx).mp hxC
    exact (h _ hx hq).elim hun (fun hn => hn hcop)

theorem first_cofactor_lt {p n : ℕ} (hp : p.Prime) (hd : p ∣ y (n + 3))
    (hf : ∀ i < n + 3, ¬ p ∣ y i) : (y (n + 1)).minFac < p := by
  let q := (y (n + 1)).minFac
  have pq : q.Prime := Nat.minFac_prime (y_gt_one (n := n + 1) (by omega)).ne'
  have hqd : q ∣ y (n + 1) := Nat.minFac_dvd _
  have hlt : first q < first p := by
    have hq : first q ≤ n + 2 := Nat.sInf_le (s := {i | 1 ≤ i ∧ q ∣ Y i})
      ⟨by omega, by rwa [Y_eq_y]⟩
    rw [first_at hd hf]
    omega
  change q < p
  rcases lt_trichotomy q p with h | h | h
  · exact h
  · exact (hlt.ne (congrArg first h)).elim
  · exact (not_lt_of_ge (first_strictMono_on_primes hp pq h).le hlt).elim

end OMA.Yellowstone

#print axioms OMA.Yellowstone.Y_injective_positive

#print axioms OMA.Yellowstone.fresh_prime_normal_form
#print axioms OMA.Yellowstone.prime_has_multiple

#print axioms OMA.Yellowstone.registered_positive_permutation

#print axioms OMA.Yellowstone.post_first_prime_iff

#print axioms OMA.Yellowstone.first_cofactor_lt
