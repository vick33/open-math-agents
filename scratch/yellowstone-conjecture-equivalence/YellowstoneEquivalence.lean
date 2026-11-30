import OMAStatements.S_oeis_a251239
import OMAStatements.S_oeis_a251541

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







namespace OMA.Yellowstone.Pair

open OMA.S_oeis_a251239
open OMA.Yellowstone

private theorem reverse_last (n : ℕ) :
    (rowList n).reverse.getD 0 0 = (rowList n).getLastD 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [row_succ, List.reverse_append, List.getLastD_concat]; rfl

private theorem reverse_prev (n : ℕ) :
    (rowList n).reverse.getD 1 0 = (rowList n).dropLast.getLastD 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [row_succ, List.reverse_append, List.dropLast_concat]
    exact reverse_last n

private theorem next_reverse (n : ℕ) :
    S_oeis_a251541.next (rowList n).reverse = next (rowList n) := by
  rw [next_eq_sInf, S_oeis_a251541.next]
  have hEq : {m | 0 < m ∧ m ∉ (rowList n).reverse ∧
      m.gcd ((rowList n).reverse.getD 0 0) = 1 ∧
      1 < m.gcd ((rowList n).reverse.getD 1 0)} = {m | Cand n m} := by
    ext x
    simp only [Set.mem_ofPred_eq, List.mem_reverse, reverse_last, reverse_prev,
      row_last, row_prev, Cand, Nat.Coprime]
    rw [Nat.gcd_comm x (y (n + 2)), Nat.gcd_comm x (y (n + 1))]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨lt_trans Nat.zero_lt_one
        (cand_gt_one (adjacent_state n).2.1 h), h⟩
  rw [hEq]

theorem terms_eq_reverse (n : ℕ) : S_oeis_a251541.terms n = (rowList n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [S_oeis_a251541.terms, ih, next_reverse, row_succ, List.reverse_append]
    rfl

theorem same_Y (n : ℕ) : S_oeis_a251541.yellowstone n = Y n := by
  unfold S_oeis_a251541.yellowstone Y
  rw [terms_eq_reverse, List.reverse_reverse]

theorem same_first (n : ℕ) : S_oeis_a251541.a n = first (Nat.nth Nat.Prime (n - 1)) := by
  unfold S_oeis_a251541.a S_oeis_a251541.prime first
  simp only [same_Y]

private noncomputable def indexPred (i : ℕ) : Prop := 1 ≤ i ∧ (Y i).Prime

private theorem indexPred_infinite : (Set.ofPred indexPred).Infinite := by
  intro hf
  have hF := hf.image Y
  have hg : {p : ℕ | p.Prime} ⊆ Y '' (Set.ofPred indexPred) := by
    intro p hp
    obtain ⟨i, hi, he⟩ := Y_surjective_positive (show p.Prime from hp).pos
    exact ⟨i, ⟨hi, he ▸ hp⟩, he⟩
  exact Nat.infinite_setOfPred_prime (hF.subset hg)

private noncomputable def primeIndex (k : ℕ) : ℕ := Nat.nth indexPred k

private theorem same_b (n : ℕ) : S_oeis_a251541.b n = primeIndex (n - 1) := by
  unfold S_oeis_a251541.b primeIndex indexPred
  simp only [same_Y]

private theorem at_indexPred (k : ℕ) : indexPred (primeIndex k) :=
  Nat.nth_mem_of_infinite indexPred_infinite k

private theorem primeIndex_mono : StrictMono primeIndex :=
  Nat.nth_strictMono indexPred_infinite

theorem prime_term_has_prior_multiple {p i : ℕ} (hp : p.Prime) (hi : 4 ≤ i) (he : Y i = p) :
    first p + 2 ≤ i := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 4 := ⟨i - 4, by omega⟩
  rw [show n + 4 = n + 3 + 1 by omega, Y_eq_y] at he
  have hg := (next_valid n).2.2
  rw [he] at hg
  have hdiv := Nat.gcd_dvd_right (y (n + 1)) p
  have hg' := (Nat.dvd_prime hp).mp hdiv |>.resolve_left hg.ne'
  have hpd : p ∣ Y (n + 2) := by
    rw [Y_eq_y, ← hg']
    exact Nat.gcd_dvd_left _ _
  have hle : first p ≤ n + 2 :=
    Nat.sInf_le (s := {i | 1 ≤ i ∧ p ∣ Y i}) ⟨by omega, hpd⟩
  omega

private def rawCand (L : List ℕ) (x : ℕ) : Prop :=
  x ∉ L ∧ (L.getLastD 0).gcd x = 1 ∧ 1 < (L.dropLast.getLastD 0).gcd x

private instance rawCandDecidable (L : List ℕ) (x : ℕ) : Decidable (rawCand L x) :=
  inferInstanceAs (Decidable
    (x ∉ L ∧ (L.getLastD 0).gcd x = 1 ∧ 1 < (L.dropLast.getLastD 0).gcd x))

private theorem explicit_next {L : List ℕ} {x : ℕ} (yes : rawCand L x)
    (no : ∀ i : Fin x, ¬ rawCand L i.val) : next L = x := by
  have hn : next L ≤ x := Nat.sInf_le (s := {v | rawCand L v}) yes
  have hn_mem : rawCand L (next L) :=
    Nat.sInf_mem (s := {v | rawCand L v}) ⟨x,yes⟩
  apply le_antisymm hn
  by_contra ht
  exact no ⟨next L, by omega⟩ hn_mem

private def initial : List ℕ :=
  [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7]

private theorem initial_certificate (n : Fin 12) :
    let L := initial.take (n.val + 3)
    let x := initial.getD (n.val + 3) 0
    rawCand L x ∧ ∀ i : Fin x, ¬ rawCand L i.val := by
  revert n
  decide

private theorem initial_row : rowList 12 = initial := by
  have pref_eq : ∀ n ≤ 12, rowList n = initial.take (n + 3) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [row_succ, ih (by omega)]
      obtain ⟨hy, hnone⟩ := initial_certificate ⟨n, by omega⟩
      rw [explicit_next hy hnone]
      have hlen : initial.length = 15 := rfl
      have hget : n + 3 < initial.length := by omega
      change initial.take (n + 3) ++ [initial.getD (n + 3) 0] = initial.take (n + 3 + 1)
      rw [List.take_succ_eq_append_getElem hget, List.getD_eq_getElem initial 0 hget]
  exact (pref_eq 12 (by decide)).trans (List.take_of_length_le (by decide))

private theorem Y_initial (i : ℕ) (hi : 1 ≤ i) (h : i ≤ 15) :
    Y i = initial.getD (i - 1) 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [Y_eq_y, ← row_get (n := 12) (by omega : k < 12 + 3), initial_row, Nat.add_sub_cancel]

private theorem initial_indexPred (i : ℕ) (hi : i ≤ 15) :
    indexPred i ↔ i = 2 ∨ i = 3 ∨ i = 9 ∨ i = 15 := by
  by_cases hp : 1 ≤ i
  · unfold indexPred
    rw [Y_initial i hp hi]
    interval_cases i <;> decide
  · have h0 : i = 0 := by omega
    subst i
    simp [indexPred]

private theorem primeIndex_of_smallest {k i : ℕ} (hi : indexPred i)
    (above : ∀ j < k, primeIndex j < i)
    (earlier : ∀ x < i, indexPred x → ∃ j < k, primeIndex j = x) : primeIndex k = i := by
  let S := {x : ℕ | indexPred x ∧ ∀ j < k, primeIndex j < x}
  have he : primeIndex k = sInf S := Nat.nth_eq_sInf indexPred k
  have hS : i ∈ S := ⟨hi, above⟩
  have hle : primeIndex k ≤ i := he.trans_le (Nat.sInf_le hS)
  have hk : primeIndex k ∈ S := he ▸ Nat.sInf_mem ⟨i, hS⟩
  apply le_antisymm hle
  by_contra h
  obtain ⟨j, hj, hj'⟩ := earlier (primeIndex k) (by omega) hk.1
  exact (hk.2 j hj).ne hj'

private theorem primeIndex_zero : primeIndex 0 = 2 := by
  apply primeIndex_of_smallest ((initial_indexPred 2 (by decide)).mpr (by decide))
  · omega
  · intro x hx hh
    have := (initial_indexPred x (by omega)).mp hh
    omega

private theorem primeIndex_one : primeIndex 1 = 3 := by
  apply primeIndex_of_smallest ((initial_indexPred 3 (by decide)).mpr (by decide))
  · intro j hj
    obtain rfl : j = 0 := by omega
    simp [primeIndex_zero]
  · intro x hx hh
    have he := (initial_indexPred x (by omega)).mp hh
    refine ⟨0, by decide, ?_⟩
    rw [primeIndex_zero]
    omega

private theorem primeIndex_two : primeIndex 2 = 9 := by
  apply primeIndex_of_smallest ((initial_indexPred 9 (by decide)).mpr (by decide))
  · intro j hj
    interval_cases j <;> simp [primeIndex_zero, primeIndex_one]
  · intro x hx hh
    have he := (initial_indexPred x (by omega)).mp hh
    obtain rfl | rfl : x = 2 ∨ x = 3 := by omega
    · exact ⟨0, by decide, primeIndex_zero⟩
    · exact ⟨1, by decide, primeIndex_one⟩

private theorem primeIndex_three : primeIndex 3 = 15 := by
  apply primeIndex_of_smallest ((initial_indexPred 15 (by decide)).mpr (by decide))
  · intro j hj
    interval_cases j <;> simp [primeIndex_zero, primeIndex_one, primeIndex_two]
  · intro x hx hh
    have he := (initial_indexPred x (by omega)).mp hh
    obtain rfl | rfl | rfl : x = 2 ∨ x = 3 ∨ x = 9 := by omega
    · exact ⟨0, by decide, primeIndex_zero⟩
    · exact ⟨1, by decide, primeIndex_one⟩
    · exact ⟨2, by decide, primeIndex_two⟩

private theorem primeIndex_seed {k : ℕ} (hk : k < 4) :
    Y (primeIndex k) = Nat.nth Nat.Prime k := by
  interval_cases k
  · rw [primeIndex_zero, Nat.nth_prime_zero_eq_two, Y_initial 2 (by decide) (by decide)]
    rfl
  · rw [primeIndex_one, Nat.nth_prime_one_eq_three, Y_initial 3 (by decide) (by decide)]
    rfl
  · rw [primeIndex_two, Nat.nth_prime_two_eq_five, Y_initial 9 (by decide) (by decide)]
    rfl
  · rw [primeIndex_three, Nat.nth_prime_three_eq_seven, Y_initial 15 (by decide) (by decide)]
    rfl

private theorem sorted_indices_unique (f : ℕ → ℕ) (mono : StrictMono f)
    (range : ∀ i, indexPred i ↔ ∃ k, f k = i) (k : ℕ) : f k = primeIndex k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    symm
    apply primeIndex_of_smallest ((range (f k)).mpr ⟨k, rfl⟩)
    · intro j hj
      rw [← ih j hj]
      exact mono hj
    · intro x hx hem
      obtain ⟨j, rfl⟩ := (range x).mp hem
      have hj : j < k := (mono.lt_iff_lt).mp hx
      exact ⟨j, hj, (ih j hj).symm⟩

private theorem current_placement_implies_order
    (h : type_of% @OMA.S_oeis_a251239.main) :
    ∀ k, Y (primeIndex k) = Nat.nth Nat.Prime k := by
  let f : ℕ → ℕ := fun k =>
    if k < 4 then primeIndex k else first (Nat.nth Nat.Prime k) + 2
  have small : ∀ {k}, k < 4 → f k = primeIndex k := fun {_} hk => if_pos hk
  have large : ∀ {k}, 4 ≤ k → f k = first (Nat.nth Nat.Prime k) + 2 :=
    fun {_} hk => if_neg (by omega)
  have fx : ∀ k, Y (f k) = Nat.nth Nat.Prime k := by
    intro k
    by_cases hk : k < 4
    · rw [small hk]
      exact primeIndex_seed hk
    · rw [large (by omega)]
      simpa using (h (k + 1) (by omega)).1
  have fp : ∀ k, indexPred (f k) := by
    intro k
    by_cases hk : k < 4
    · rw [small hk]
      exact at_indexPred k
    · refine ⟨?_, ?_⟩
      · rw [large (by omega)]
        omega
      · rw [fx]
        exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  have large_after_seed {k} (hk : 4 ≤ k) : 15 < f k := by
    by_contra hn
    have h15 : f k ≤ 15 := by omega
    have hmatch : ∃ j < 4, primeIndex j = f k := by
      rcases (initial_indexPred (f k) h15).mp (fp k) with hh | hh | hh | hh
      · exact ⟨0, by decide, primeIndex_zero.trans hh.symm⟩
      · exact ⟨1, by decide, primeIndex_one.trans hh.symm⟩
      · exact ⟨2, by decide, primeIndex_two.trans hh.symm⟩
      · exact ⟨3, by decide, primeIndex_three.trans hh.symm⟩
    obtain ⟨j, hj, he⟩ := hmatch
    have hy := primeIndex_seed hj
    rw [he, fx] at hy
    have := Nat.nth_injective Nat.infinite_setOfPred_prime hy
    omega
  have mono : StrictMono f := by
    intro j k hj
    by_cases hk : k < 4
    · rw [small hk, small (by omega)]
      exact primeIndex_mono hj
    · by_cases hj' : j < 4
      · have hb := primeIndex_mono.monotone (show j ≤ 3 by omega)
        rw [primeIndex_three] at hb
        rw [small hj']
        exact hb.trans_lt (large_after_seed (by omega))
      · rw [large (by omega), large (by omega)]
        have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
        have hq := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
        have hpq := Nat.nth_strictMono Nat.infinite_setOfPred_prime hj
        exact Nat.add_lt_add_right (first_strictMono_on_primes hp hq hpq) 2
  have ran : ∀ i, indexPred i ↔ ∃ k, f k = i := by
    intro i
    constructor
    · intro hi
      let k := Nat.count Nat.Prime (Y i)
      have hk : Nat.nth Nat.Prime k = Y i := Nat.nth_count hi.2
      have hf := fx k
      rw [hk] at hf
      exact ⟨k, Y_injective_positive (fp k).1 hi.1 hf⟩
    · rintro ⟨k, rfl⟩
      exact fp k
  intro k
  rw [← sorted_indices_unique f mono ran]
  exact fx k

theorem a251239_implies_a251541 :
    (type_of% @OMA.S_oeis_a251239.main) → (type_of% @OMA.S_oeis_a251541.main) := by
  intro h n hn
  rw [same_first, same_b]
  have hp := current_placement_implies_order h (n - 1)
  have h' := (h n hn).1
  have hpos := (at_indexPred (n - 1)).1
  exact Y_injective_positive (by omega) hpos (h'.trans hp.symm)

private theorem other_placement_implies_order
    (h : type_of% @OMA.S_oeis_a251541.main) :
    ∀ k, Y (primeIndex k) = Nat.nth Nat.Prime k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 4
    · exact primeIndex_seed hk
    let i := primeIndex k
    let p := Y i
    let j := Nat.count Nat.Prime p
    have hpp : p.Prime := (at_indexPred k).2
    have hp : Nat.nth Nat.Prime j = p := Nat.nth_count hpp
    have hi : 4 ≤ i := by
      have hlt : primeIndex 3 < i := primeIndex_mono (by omega)
      rw [primeIndex_three] at hlt
      omega
    have hfirst : first p + 2 ≤ i := prime_term_has_prior_multiple hpp hi rfl
    have he := h (k + 1) (by omega)
    rw [same_first, same_b, Nat.add_sub_cancel] at he
    have hjk : j ≤ k := by
      by_contra hjk
      have hk' := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
      have hpa : Nat.nth Nat.Prime k < p := by
        rw [← hp]
        exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
      have hlt : first (Nat.nth Nat.Prime k) < first p :=
        first_strictMono_on_primes hk' hpp hpa
      change first (Nat.nth Nat.Prime k) + 2 = i at he
      omega
    have hje : j = k := by
      by_contra hje
      have hj : j < k := by omega
      have hEq : Y (primeIndex j) = Y (primeIndex k) := (ih j hj).trans hp
      have hi' := Y_injective_positive (at_indexPred j).1 (at_indexPred k).1 hEq
      exact hje (primeIndex_mono.injective hi')
    rw [hje] at hp
    exact hp.symm

theorem a251541_implies_a251239 :
    (type_of% @OMA.S_oeis_a251541.main) → (type_of% @OMA.S_oeis_a251239.main) := by
  intro h n hn
  have he := h n hn
  rw [same_first, same_b] at he
  have hp := other_placement_implies_order h (n - 1)
  rw [← he] at hp
  refine ⟨hp, fun i hi hie => ?_⟩
  exact Y_injective_positive hi (by omega) (hie.trans hp.symm)

theorem a251239_iff_a251541 :
    (type_of% @OMA.S_oeis_a251239.main) ↔ (type_of% @OMA.S_oeis_a251541.main) :=
  ⟨a251239_implies_a251541, a251541_implies_a251239⟩

end OMA.Yellowstone.Pair

#print axioms OMA.Yellowstone.Pair.terms_eq_reverse
#print axioms OMA.Yellowstone.Pair.prime_term_has_prior_multiple

#print axioms OMA.Yellowstone.Pair.primeIndex_seed

#print axioms OMA.Yellowstone.Pair.a251239_iff_a251541
