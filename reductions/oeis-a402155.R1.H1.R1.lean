import OMAReductions.R_oeis_a402155_R1

/-!
# A402155: isolate the possible first reflected discrepancy

Ferudun establishes an unspecified uniform bound for each reflected pair in
https://oeis.org/A402155/a402155.txt, section 3.7, using the
Holroyd–Propp harmonic-potential argument. This file connects such a potential
to the exact indexed walk and counts departures from the bottom row.

The explicit three-rotor envelope H1 is independently supported by a 100-bit
ball DFT and analytic tail estimates at
https://github.com/vick33/open-math-agents/blob/536705e368e83e055480bd6e959941c2d46e497a/handoffs/oeis-a402155-reflected-pair.md
The analytic argument is a remaining formalization. H2 isolates two dynamical
possibilities at this pair. H3 concerns the farther pairs.
-/

namespace OMA.R_oeis_a402155_R1_H1_R1

open OMA.S_oeis_a402155 Finset

/-- A potential for the boundary dipole, with explicit corrections at three central rotors. -/
def H1 : Prop :=
  ∃ (h : ℤ × ℤ → ℝ) (w : ℤ × ℤ → ℕ → ℝ),
    h (0,1) = 0 ∧
    (∀ x : ℤ, h (x,0) = (if x = 1 then 1 else 0) - (if x = -1 then 1 else 0)) ∧
    (∀ v, w v 0 = 0) ∧
    (∀ v : ℤ × ℤ, v.2 ≠ 0 → ∀ r < 4, w v ((r+1)%4) - w v r = h (v+dir r) - h v) ∧
    ∀ V : Finset (ℤ × ℤ), {(-1,1),(0,1),(1,1)} ⊆ V → (∀ v ∈ V, 0 < v.2) →
    ∀ r : ℤ × ℤ → ℕ, (∀ v ∈ V, r v < 4) →
      let minus := r (-1,1) = 1 ∧ (r (0,1) = 0 ∨ r (0,1) = 1) ∧ r (1,1) = 0
      let plus := r (-1,1) = 0 ∧ (r (0,1) = 2 ∨ r (0,1) = 3) ∧ r (1,1) = 1
      (-(if minus then (5:ℝ)/2 else 1999/1000) ≤ ∑ v ∈ V, w v (r v) ∧
        ∑ v ∈ V, w v (r v) ≤ (if plus then (5:ℝ)/2 else 1999/1000))

/-- Exclude the two residual bottom-row departure configurations. -/
def H2 : Prop :=
  ∀ t : ℕ, (st t).pos.2 = 0 →
    let r := (st t).rot
    let d := (Nat.count (fun j => (st j).pos = (1,1)) t : ℤ) -
      Nat.count (fun j => (st j).pos = (-1,1)) t
    ((r (-1,1) = 0 ∧ (r (0,1) = 2 ∨ r (0,1) = 3) ∧ r (1,1) = 1) → d ≠ 5) ∧
    ((r (-1,1) = 1 ∧ (r (0,1) = 0 ∨ r (0,1) = 1) ∧ r (1,1) = 0) → d ≠ -5)

/-- The reflected landing sites at distance at least two. -/
def H3 : Prop := ∀ N : ℕ, ∀ m : ℤ, 2 ≤ m → |(c N m : ℤ) - c N (-m)| ≤ 1

theorem rot_step (t : ℕ) : st (t+1) = step (st t) := Function.iterate_succ_apply' _ _ _

theorem phase_lt (t : ℕ) (v : ℤ × ℤ) : (st t).rot v < 4 := by
  induction t with
  | zero => norm_num [st, init]
  | succ t ih =>
    rw [rot_step, step]
    split_ifs with h
    · exact ih
    · by_cases hv : v = (st t).pos
      · subst v
        simp [Function.update_self, Nat.mod_lt]
      · simpa [Function.update_of_ne hv] using ih

theorem finite_time_balance (h : ℤ × ℤ → ℝ) (w : ℤ × ℤ → ℕ → ℝ)
    (wz : ∀ v, w v 0 = 0)
    (wc : ∀ v : (ℤ × ℤ), v.2 ≠ 0 → ∀ r < 4, w v ((r+1)%4) - w v r = h (v+dir r) - h v) (t : ℕ) (V : Finset (ℤ × ℤ))
    (hV : ∀ j < t, (st j).pos.2 ≠ 0 → (st j).pos ∈ V) :
    h (st t).pos - h (0,1) +
      (∑ i ∈ range t, if (st i).pos.2 = 0 then h (st i).pos - h (0,1) else 0) = ∑ v ∈ V, w v ((st t).rot v) := by
  induction t with
  | zero => simp [st, init, wz]
  | succ t ih =>
    have hv₀ := hV t (by omega)
    have ih' := ih (fun j hj => hV j (by omega))
    rw [rot_step, sum_range_succ]
    by_cases hz : (st t).pos.2 = 0
    · simp [step, hz] at ih' ⊢
      linarith
    · have hv := hv₀ hz
      simp only [step, if_neg hz, add_zero]
      rw [← sum_erase_add _ _ hv] at ih' ⊢
      have hs : ∑ v ∈ V.erase (st t).pos,
          w v ((Function.update (st t).rot (st t).pos (((st t).rot (st t).pos + 1) % 4)) v) =
          ∑ v ∈ V.erase (st t).pos, w v ((st t).rot v) := by
        apply sum_congr rfl
        intro v hv'
        rw [Function.update_of_ne (mem_erase.mp hv').1]
      rw [hs, Function.update_self]
      have hc := wc (st t).pos hz _ (phase_lt t (st t).pos)
      linarith

theorem indexed_past (h : ℤ × ℤ → ℝ) (t : ℕ) :
    (∑ i ∈ range t, if (st i).pos.2 = 0 then h (st i).pos - h (0,1) else 0) =
      ∑ j ∈ Icc 1 (Nat.count (fun j : ℕ => (st j).pos.2 = 0) t), (h (a j, 0) - h (0,1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih, Nat.count_succ]
    by_cases hz : (st t).pos.2 = 0
    · simp only [if_pos hz]
      rw [sum_Icc_succ_top (by omega : 1 ≤ Nat.count (fun j : ℕ => (st j).pos.2 = 0) t + 1)]
      congr 2
      have ha : a (Nat.count (fun j : ℕ => (st j).pos.2 = 0) t + 1) = (st t).pos.1 := by
        unfold a
        simp only [Nat.add_sub_cancel]
        exact congrArg (fun k => (st k).pos.1) (Nat.nth_count hz)
      rw [ha]
      exact congrArg h (Prod.ext rfl hz)
    · simp [hz]

theorem count_as_sum (N : ℕ) (m : ℤ) :
    (c N m : ℝ) = ∑ n ∈ Icc 1 N, (if a n = m then (1:ℝ) else 0) := by
  classical
  simp [c]


theorem height_nonnegative (t : ℕ) : 0 ≤ (st t).pos.2 := by
  induction t with
  | zero => norm_num [st, init]
  | succ t ih =>
    rw [rot_step, step]
    split_ifs with hz
    · norm_num
    · have hdir (r : ℕ) : -1 ≤ (dir r).2 := by
        unfold dir
        split_ifs <;> norm_num
      change 0 ≤ (st t).pos.2 + (dir _).2
      have := hdir ((st t).rot (st t).pos)
      omega

theorem count_dipole (m : ℤ) (N : ℕ) :
    (c N m : ℝ) - (c N (-m) : ℝ) = ∑ n ∈ Icc 1 N, ((if a n = m then (1:ℝ) else 0) - (if a n = -m then (1:ℝ) else 0)) := by
  simp only [count_as_sum, sum_sub_distrib]

theorem phase_eq_visits (v : ℤ × ℤ) (hy : v.2 ≠ 0) (t : ℕ) :
    (st t).rot v = Nat.count (fun j => (st j).pos = v) t % 4 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rot_step, step]
    have hv : Nat.count (fun j => (st j).pos = v) (t+1) = Nat.count (fun j => (st j).pos = v) t + (if (st t).pos = v then 1 else 0) := by
      simp only [Nat.count_succ]
    rw [hv]
    by_cases hp : (st t).pos = v
    · simp [hp, hy, ih, Nat.add_mod]
    · simp [hp]
      split_ifs with hz <;> simpa [Function.update_of_ne (Ne.symm hp)] using ih

theorem south_visits (v : ℤ × ℤ) (hy : v.2 ≠ 0) (t : ℕ) :
    Nat.count ((fun j => (st j).pos = v ∧ (st j).rot v = 0)) t = (Nat.count (fun j => (st j).pos = v) t + 3)/4 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.count_succ, ih]
    rw [Nat.count_succ]
    by_cases hp : (st t).pos = v
    · simp only [hp, true_and, if_true]
      have h := phase_eq_visits v hy t
      rw [h]
      split_ifs <;> omega
    · simp [hp]

theorem next_on_axis (x : ℤ) (t : ℕ) :
    (st (t+1)).pos = (x,0) ↔ ((st t).pos = (x,1) ∧ (st t).rot (x,1) = 0) := by
  rw [rot_step, step]
  by_cases hz : (st t).pos.2 = 0
  · have hn : (st t).pos ≠ (x,1) := by
      intro he
      simp [he] at hz
    simp [hz, hn]
  · simp only [if_neg hz]
    have hp := height_nonnegative t
    have hr := phase_lt t (st t).pos
    generalize he : (st t).rot (st t).pos = d at *
    interval_cases d <;> norm_num [dir, Prod.ext_iff] at * <;>
      constructor <;> intro H
    all_goals first | omega | (have epos : (st t).pos = (x,1) := Prod.ext (by omega) (by omega)
                               rw [epos] at he
                               simp [epos, he] at *)

theorem c_succ (n : ℕ) (x : ℤ) :
    c (n+1) x = c n x + (if a (n+1) = x then 1 else 0) := by
  have H := sum_Icc_succ_top (by omega : 1 ≤ n+1)
    (fun j => (if a j = x then (1:ℝ) else 0))
  rw [← count_as_sum, ← count_as_sum] at H
  split_ifs at * <;> exact_mod_cast H

theorem counted_boundary (x : ℤ) (t : ℕ) :
    c (Nat.count (fun j : ℕ => (st j).pos.2 = 0) t) x = Nat.count (fun i => (st i).pos = (x,0)) t := by
  induction t with
  | zero => simp [c]
  | succ t ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases hz : (st t).pos.2 = 0
    · simp only [if_pos hz, c_succ, ih]
      have ha : a (Nat.count (fun j : ℕ => (st j).pos.2 = 0) t + 1) = (st t).pos.1 := by
        unfold a
        simp only [Nat.add_sub_cancel]
        exact congrArg (fun k => (st k).pos.1) (Nat.nth_count hz)
      simp [ha, Prod.ext_iff, show (st t).pos.2 = 0 from hz]
    · have hn : (st t).pos ≠ (x,0) := fun h => hz (congrArg Prod.snd h)
      simp [hz, hn, ih]

theorem counted_south (x : ℤ) (t : ℕ) :
    c (Nat.count (fun j : ℕ => (st j).pos.2 = 0) (t+1)) x = (Nat.count (fun j => (st j).pos = (x,1)) t + 3)/4 := by
  rw [counted_boundary, ← south_visits (x,1) (by decide : (1:ℤ) ≠ 0)]
  induction t with
  | zero =>
    rw [Nat.count_succ]
    change (0 + (if ((0,1) : ℤ × ℤ) = (x,0) then 1 else 0)) = 0
    simp
  | succ t ih =>
    rw [Nat.count_succ, Nat.count_succ ((fun j => (st j).pos = (x,1) ∧ (st j).rot (x,1) = 0)), ih]
    simp only [next_on_axis]

theorem one_at_hit (env : H1) (dyn : H2)
    (t : ℕ) (ht : (st t).pos.2 = 0) :
    |(c (Nat.count (fun j : ℕ => (st j).pos.2 = 0) (t+1)) 1 : ℤ) -
      c (Nat.count (fun j : ℕ => (st j).pos.2 = 0) (t+1)) (-1)| ≤ 1 := by
  obtain ⟨h,w,hsrc,hbd,wz,wc,hw⟩ := env
  let visited := (((range (t+1)).image (fun i => (st i).pos)).filter (fun v => 0 < v.2))
  let V := visited ∪ ({(-1,1),(0,1),(1,1)} : Finset (ℤ × ℤ))
  have hV : ∀ i < t+1, (st i).pos.2 ≠ 0 → (st i).pos ∈ V := by
    intro i hi hy
    apply mem_union_left
    apply mem_filter.mpr
    exact ⟨mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩, lt_of_le_of_ne (height_nonnegative i) (Ne.symm hy)⟩
  have hpos : ∀ v ∈ V, 0 < v.2 := by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · exact (mem_filter.mp hv).2
    · simp at hv
      rcases hv with rfl|rfl|rfl <;> norm_num
  have hreset : st (t+1) = ⟨(st t).rot,(0,1)⟩ := by
    rw [rot_step]
    simp [step, show (st t).pos.2 = 0 from ht]
  have he := finite_time_balance h w wz wc (t+1) V hV
  rw [hreset, sub_self, zero_add, indexed_past] at he
  simp only [hbd, hsrc, sub_zero, ← count_dipole] at he
  have hbounds := hw V (subset_union_right) hpos (st t).rot (fun v _ => phase_lt t v)
  dsimp only at hbounds
  rw [← he] at hbounds
  let D : ℤ := (c (Nat.count (fun j : ℕ => (st j).pos.2 = 0) (t+1)) 1 : ℤ) - c (Nat.count (fun j : ℕ => (st j).pos.2 = 0) (t+1)) (-1)
  have hreal : (D : ℝ) = (c (Nat.count (fun j : ℕ => (st j).pos.2 = 0) (t+1)) 1 : ℝ) - c (Nat.count (fun j : ℕ => (st j).pos.2 = 0) (t+1)) (-1) := by
    simp [D]
  rw [← hreal] at hbounds
  have hcPos := counted_south 1 t
  have hcNeg := counted_south (-1) t
  have hrPos := phase_eq_visits (1,1) (by decide : (1:ℤ) ≠ 0) t
  have hrNeg := phase_eq_visits (-1,1) (by decide : (1:ℤ) ≠ 0) t
  have hhi : D ≤ 1 := by
    by_cases hp : ((st t).rot (-1,1) = 0 ∧ ((st t).rot (0,1) = 2 ∨ (st t).rot (0,1) = 3) ∧ (st t).rot (1,1) = 1)
    · have hlt : (D:ℝ) < 3 := lt_of_le_of_lt hbounds.2 (by simp [hp]; norm_num)
      have hlt' : D < 3 := by exact_mod_cast hlt
      have hd := (dyn t ht).1 hp
      obtain ⟨hl, _, hr⟩ := hp
      dsimp [D] at *
      omega
    · have hlt : (D:ℝ) < 2 := lt_of_le_of_lt hbounds.2 (by simp [hp]; norm_num)
      exact Int.le_of_lt_add_one (by exact_mod_cast hlt)
  have hlo : -1 ≤ D := by
    by_cases hm : ((st t).rot (-1,1) = 1 ∧ ((st t).rot (0,1) = 0 ∨ (st t).rot (0,1) = 1) ∧ (st t).rot (1,1) = 0)
    · have hlt : (-3:ℝ) < D := lt_of_lt_of_le (by simp [hm]; norm_num) hbounds.1
      have hlt' : -3 < D := by exact_mod_cast hlt
      have hd := (dyn t ht).2 hm
      obtain ⟨hl, _, hr⟩ := hm
      dsimp [D] at *
      omega
    · have hlt : (-2:ℝ) < D := lt_of_lt_of_le (by simp [hm]; norm_num) hbounds.1
      have hlt' : -2 < D := by exact_mod_cast hlt
      omega
  exact abs_le.mpr ⟨hlo,hhi⟩

theorem one_all (env : H1) (dyn : H2) (N : ℕ) :
    |(c N 1 : ℤ) - c N (-1)| ≤ 1 := by
  induction N with
  | zero => simp [c]
  | succ n ih =>
    by_cases hz : Nat.nth (fun j : ℕ => (st j).pos.2 = 0) n = 0
    · have ha : a (n+1) = 0 := by
        unfold a
        simp only [Nat.add_sub_cancel]
        change (st (Nat.nth (fun j : ℕ => (st j).pos.2 = 0) n)).pos.1 = 0
        rw [hz]
        rfl
      simpa [c_succ, ha] using ih
    · have hc : Nat.count (fun j : ℕ => (st j).pos.2 = 0) (Nat.nth (fun j : ℕ => (st j).pos.2 = 0) n + 1) = n+1 :=
        Nat.count_nth_succ (fun hf => Nat.lt_card_toFinset_of_nth_ne_zero hz hf)
      rw [← hc]
      exact one_at_hit env dyn _ (Nat.nth_mem_of_ne_zero hz)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a402155_R1.H1 := by
  intro env dyn far N m
  have one := one_all env dyn N
  by_cases hp : 2 ≤ m
  · exact far N m hp
  by_cases hn : 2 ≤ -m
  · simpa only [neg_neg, abs_sub_comm] using far N (-m) hn
  have hor : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases hor with rfl|rfl|rfl
  · simpa only [neg_neg, abs_sub_comm] using one
  · simp
  · exact one

end OMA.R_oeis_a402155_R1_H1_R1
