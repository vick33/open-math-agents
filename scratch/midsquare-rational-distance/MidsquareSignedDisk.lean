import OMAStatements.S_mse_4806891

/-!
The obstruction to rational distances on a square's edge, following
Roy Barbara, The Mathematical Gazette 95 (2011), pp. 59–61,
https://doi.org/10.1017/S0025557200002333.

The signed square coordinates were documented by @masmt555 in Left to Solve
notes #552114 and #552616 on https://lefttosolve.com/p/mse-4806891.
Lean formalization by @vick33.
-/

namespace BarbaraMidsquare

private theorem sq_mod_two (x : ℤ) : x ^ 2 % 2 = x % 2 := by
  rw [pow_two, Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [h]

private theorem sq_mod_four (x : ℤ) : x ^ 2 % 4 = x % 2 := by
  rw [pow_two, Int.mul_emod]
  have h0 := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 4)
  have ht : x % 4 % 2 = x % 2 := by omega
  interval_cases hx : x % 4 <;> norm_num [hx] at ht ⊢ <;> omega

private theorem two_mul_mod_four {p q : ℤ}
    (h : p % 2 = 0 ∧ q % 2 = 1 ∨ p % 2 = 1 ∧ q % 2 = 0) : (2 * p * q) % 4 = 0 := by
  rcases h with ⟨hp, _⟩ | ⟨_, hq⟩
  · have hh : p = 2 * (p / 2) := by omega
    rw [hh, show 2 * (2 * (p / 2)) * q = ((p / 2) * q) * 4 by ring]
    omega
  · have hh : q = 2 * (q / 2) := by omega
    rw [hh, show 2 * p * (2 * (q / 2)) = (p * (q / 2)) * 4 by ring]
    omega

private theorem coprime_sq_sum_mul {a b : ℤ} (h : IsCoprime a b) :
    IsCoprime (a ^ 2 + b ^ 2) (a * b) := by
  have ha := (h.symm.pow_left (m := 2)).add_mul_left_left a
  have hb := (h.pow_left (m := 2)).add_mul_left_left b
  rw [← pow_two, add_comm] at ha
  rw [← pow_two] at hb
  exact ha.mul_right hb

private theorem coprime_sq_sub_mul {a b : ℤ} (h : IsCoprime a b) :
    IsCoprime (a ^ 2 - b ^ 2) (a * b) := by
  have ha := (h.symm.pow_left (m := 2)).neg_left.add_mul_left_left a
  have hb := (h.pow_left (m := 2)).add_mul_left_left (-b)
  rw [← pow_two, add_comm, ← sub_eq_add_neg] at ha
  rw [mul_neg, ← pow_two, ← sub_eq_add_neg] at hb
  exact ha.mul_right hb

private theorem eq_odd_leg (a b c : ℤ) (hab : IsCoprime a b)
    (h : PythagoreanTriple (a ^ 2 + b ^ 2) (a * b) c) :
    (a ^ 2 + b ^ 2) % 2 = 1 := by
  obtain ⟨p, q, hh | hh, _, _, hpar⟩ := PythagoreanTriple.coprime_classification.mp
    ⟨h, Int.isCoprime_iff_gcd_eq_one.mp (coprime_sq_sum_mul hab)⟩
  · rw [hh.1, Int.sub_emod, sq_mod_two, sq_mod_two]
    rcases hpar with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> norm_num [hp, hq]
  · have hv : (a ^ 2 + b ^ 2) % 4 = 0 := hh.1 ▸ two_mul_mod_four hpar
    rw [Int.add_emod, sq_mod_four, sq_mod_four] at hv
    have he : a % 2 = 0 ∧ b % 2 = 0 := by omega
    have hu := hab.isUnit_of_dvd' (show (2 : ℤ) ∣ a by exact Int.dvd_of_emod_eq_zero he.1)
      (show (2 : ℤ) ∣ b by exact Int.dvd_of_emod_eq_zero he.2)
    norm_num [Int.isUnit_iff] at hu

private theorem split_square {d c z : ℤ} (hd : d ≠ 0) (h : c ^ 2 = d ^ 2 * z) :
    ∃ t : ℤ, c = d * t ∧ t ^ 2 = z := by
  obtain ⟨t, ht⟩ := (Int.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (show d ^ 2 ∣ c ^ 2 by
    exact ⟨z, h⟩)
  refine ⟨t, ht, mul_left_cancel₀ (pow_ne_zero 2 hd) ?_⟩
  calc
    d ^ 2 * t ^ 2 = (d * t) ^ 2 := by ring
    _ = c ^ 2 := by rw [← ht]
    _ = d ^ 2 * z := h

private theorem factor_rectangle {u b p q : ℤ} (hu : 0 < u) (hb : 0 < b)
    (hp : 0 < p) (h : u * b = p * q) :
    ∃ x z t y : ℤ, 0 < x ∧ 0 < z ∧ 0 < t ∧ 0 < y ∧
      IsCoprime z t ∧ u = x * z ∧ p = x * t ∧ b = t * y ∧ q = z * y := by
  have hg : 0 < Int.gcd u p := Nat.pos_of_ne_zero (fun hh =>
    hu.ne' (Int.gcd_eq_zero_iff.mp hh).1)
  obtain ⟨kx, z, t, hkx, hzt, huz, hpt⟩ := Int.exists_gcd_one' hg
  let x : ℤ := kx
  have hx : 0 < x := by dsimp [x]; exact_mod_cast hkx
  have hz : 0 < z := by
    rw [huz] at hu
    exact pos_of_mul_pos_left hu (by positivity)
  have ht : 0 < t := by
    rw [hpt] at hp
    exact pos_of_mul_pos_left hp (by positivity)
  have hrel : z * b = t * q := by
    apply mul_left_cancel₀ hx.ne'
    calc
      x * (z * b) = u * b := by rw [huz]; change (kx : ℤ) * (z * b) = _; ring
      _ = p * q := h
      _ = x * (t * q) := by rw [hpt]; change _ = (kx : ℤ) * (t * q); ring
  have hcop := Int.isCoprime_iff_gcd_eq_one.mpr hzt
  obtain ⟨y, hby⟩ := hcop.symm.dvd_of_dvd_mul_left
    (show t ∣ z * b by rw [hrel]; exact dvd_mul_right _ _)
  have hy : 0 < y := by rw [hby] at hb; exact pos_of_mul_pos_right hb ht.le
  have hqz : q = z * y := by
    apply mul_left_cancel₀ ht.ne'
    rw [← hrel, hby]
    ring
  exact ⟨x, z, t, y, hx, hz, ht, hy, hcop,
    by simpa [x, mul_comm] using huz, by simpa [x, mul_comm] using hpt, hby, hqz⟩

private theorem convert_relation {x y z t : ℤ}
    (hx : 0 < x) (hz : 0 < z) (ht : 0 < t) (hxy : IsCoprime x y)
    (hzt : IsCoprime z t) (hyodd : y % 2 = 1)
    (h : t ^ 2 * (x ^ 2 - y ^ 2) = z ^ 2 * (4 * x ^ 2 + y ^ 2)) :
    t ^ 2 + z ^ 2 = x ^ 2 ∧ PythagoreanTriple y (2 * z) t := by
  obtain ⟨d, hd⟩ := (hzt.pow (m := 2) (n := 2)).dvd_of_dvd_mul_left
    (show z ^ 2 ∣ t ^ 2 * (x ^ 2 - y ^ 2) by rw [h]; exact dvd_mul_right _ _)
  have hd' : 4 * x ^ 2 + y ^ 2 = d * t ^ 2 := by
    apply mul_left_cancel₀ (a := z ^ 2) (pow_ne_zero 2 hz.ne')
    calc
      z ^ 2 * (4 * x ^ 2 + y ^ 2) = t ^ 2 * (x ^ 2 - y ^ 2) := h.symm
      _ = z ^ 2 * (d * t ^ 2) := by rw [hd]; ring
  have hdpos : 0 < d := by
    have hpos : 0 < 4 * x ^ 2 + y ^ 2 := by positivity
    rw [hd'] at hpos
    exact pos_of_mul_pos_left hpos (by positivity)
  have hdx : d ∣ 5 * x ^ 2 := ⟨z ^ 2 + t ^ 2, by nlinarith only [hd, hd']⟩
  have hdy : d ∣ 5 * y ^ 2 := ⟨t ^ 2 - 4 * z ^ 2, by nlinarith only [hd, hd']⟩
  obtain ⟨v, w, hvw⟩ := hxy.pow (m := 2) (n := 2)
  have hd5 : d ∣ (5 : ℤ) := by
    have hv := dvd_mul_of_dvd_right hdx v
    have hw := dvd_mul_of_dvd_right hdy w
    have h5eq : v * (5 * x ^ 2) + w * (5 * y ^ 2) = 5 := by
      linear_combination 5 * hvw
    exact h5eq ▸ dvd_add hv hw
  have hd5n : d.natAbs ∣ (5 : ℕ) := by
    rcases hd5 with ⟨j, hj⟩
    exact ⟨j.natAbs, by simpa [Int.natAbs_mul] using congrArg Int.natAbs hj⟩
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd5n with h1 | h5
  · have hd1 : d = 1 := by omega
    subst d
    have hl : x ^ 2 = y ^ 2 + z ^ 2 := by nlinarith only [hd]
    have hr : t ^ 2 = (2 * x) ^ 2 + y ^ 2 := by nlinarith only [hd']
    have hxodd : x % 2 = 1 := by
      by_contra!
      have hbad : y ^ 2 % 4 + z ^ 2 % 4 = x ^ 2 % 4 ∨
          y ^ 2 % 4 + z ^ 2 % 4 = x ^ 2 % 4 + 4 := by
        have hmod := congrArg (fun m : ℤ => m % 4) hl
        rw [Int.add_emod] at hmod
        omega
      rw [sq_mod_four, sq_mod_four, sq_mod_four] at hbad
      omega
    -- The even leg is 2x, with x odd, so its primitive triple would
    -- require a leg equal to twice an odd number to be a multiple of four.
    have hxy2 : IsCoprime y (2 * x) := by
      have hy2 : IsCoprime y (2 : ℤ) := ⟨1, -(y / 2), by omega⟩
      exact hy2.mul_right hxy.symm
    have hh : PythagoreanTriple y (2 * x) t := by
      unfold PythagoreanTriple
      nlinarith only [hr]
    obtain ⟨p, q, _, hpq, _, _, hpqpar, _⟩ :=
      hh.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hxy2) hyodd ht
    have hnot := two_mul_mod_four hpqpar
    rw [← hpq] at hnot
    omega
  · have hd5' : d = 5 := by omega
    refine ⟨by nlinarith only [hd, hd', hd5'], ?_⟩
    unfold PythagoreanTriple
    nlinarith only [hd, hd', hd5']

private theorem descend_even {a b c : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : IsCoprime a b)
    (haeven : a % 2 = 0) (hbodd : b % 2 = 1)
    (h : PythagoreanTriple (a ^ 2 + b ^ 2) (a * b) c) :
    ∃ r s x : ℤ, 0 < r ∧ 0 < s ∧ 0 < x ∧ x < c ∧
      PythagoreanTriple (r ^ 2 + s ^ 2) (r * s) x := by
  obtain ⟨p, q, hsum, hprod, _, _, _, hp0⟩ := h.coprime_classification'
    (Int.isCoprime_iff_gcd_eq_one.mp (coprime_sq_sum_mul hab))
    (eq_odd_leg a b c hab h) hc
  have hp : 0 < p := by
    by_contra! hn
    have hh : p = 0 := by omega
    rw [hh, mul_zero, zero_mul] at hprod
    exact (mul_pos ha hb).ne' hprod
  let u := a / 2
  have ha2 : a = 2 * u := by dsimp [u]; omega
  have hu : 0 < u := by omega
  have hub : u * b = p * q := by
    rw [ha2] at hprod
    nlinarith only [hprod]
  obtain ⟨x, z, t, y, hx, hz, ht, hy, hzt, huz, hpt, hby, hqz⟩ :=
    factor_rectangle hu hb hp hub
  have hxa : x ∣ a := ⟨2 * z, by rw [ha2, huz]; ring⟩
  have hza : z ∣ a := ⟨2 * x, by rw [ha2, huz]; ring⟩
  have hyb : y ∣ b := ⟨t, by rw [hby, mul_comm]⟩
  have hxy := (hab.of_isCoprime_of_dvd_left hxa).of_isCoprime_of_dvd_right hyb
  have hyz := (hab.symm.of_isCoprime_of_dvd_left hyb).of_isCoprime_of_dvd_right hza
  have hyodd : y % 2 = 1 := by
    rw [hby, Int.mul_emod] at hbodd
    rcases Int.emod_two_eq_zero_or_one y with h0 | h1
    · simp [h0] at hbodd
    · exact h1
  have hr : t ^ 2 * (x ^ 2 - y ^ 2) = z ^ 2 * (4 * x ^ 2 + y ^ 2) := by
    rw [ha2, huz, hby, hpt, hqz] at hsum
    linear_combination -hsum
  obtain ⟨htriple, hsmall⟩ := convert_relation hx hz ht hxy hzt hyodd hr
  have hy2 : IsCoprime y (2 : ℤ) := ⟨1, -(y / 2), by omega⟩
  obtain ⟨r, s, _, hrs, hts, _, _, hr0⟩ := hsmall.coprime_classification'
    (Int.isCoprime_iff_gcd_eq_one.mp (hy2.mul_right hyz)) hyodd ht
  have hrpos : 0 < r := by
    by_contra! hn
    have hh : r = 0 := by omega
    rw [hh, mul_zero, zero_mul] at hrs
    omega
  have hspos : 0 < s := pos_of_mul_pos_right
    (show 0 < 2 * r * s by rw [← hrs]; positivity) (by positivity)
  have hxu : x ≤ u := by
    rw [huz]
    exact le_mul_of_one_le_right hx.le (by omega)
  have hlegSq : (a ^ 2 + b ^ 2) ^ 2 + (a * b) ^ 2 = c ^ 2 := by
    simpa [PythagoreanTriple, pow_two] using h
  have hleg : a ^ 2 + b ^ 2 < c :=
    (sq_lt_sq₀ (by positivity) hc.le).mp (by
      have hh : 0 < (a * b) ^ 2 := by positivity
      linarith)
  have hac : a < c := by
    have haa : a ≤ a ^ 2 := by
      have hh := mul_nonneg ha.le (sub_nonneg.mpr (show 1 ≤ a by omega))
      nlinarith only [hh]
    have hbb : 0 ≤ b ^ 2 := sq_nonneg b
    linarith
  refine ⟨r, s, x, hrpos, hspos, hx, by omega, ?_⟩
  unfold PythagoreanTriple
  have hzrs : z = r * s := by nlinarith only [hrs]
  rw [← hts, ← hzrs]
  simpa [pow_two] using htriple

private theorem descend_primitive {a b c : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : IsCoprime a b)
    (h : PythagoreanTriple (a ^ 2 + b ^ 2) (a * b) c) :
    ∃ r s x : ℤ, 0 < r ∧ 0 < s ∧ 0 < x ∧ x < c ∧
      PythagoreanTriple (r ^ 2 + s ^ 2) (r * s) x := by
  have hpar := eq_odd_leg a b c hab h
  rw [Int.add_emod, sq_mod_two, sq_mod_two] at hpar
  rcases Int.emod_two_eq_zero_or_one a with h0 | h1
  · exact descend_even ha hb hc hab h0 (by omega) h
  · apply descend_even hb ha hc hab.symm (by omega) h1
    rwa [add_comm, mul_comm]

private theorem no_solution_of_height (n : ℕ) : ∀ a b c : ℤ,
    0 < a → 0 < b → 0 < c → c.natAbs = n →
      PythagoreanTriple (a ^ 2 + b ^ 2) (a * b) c → False := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c ha hb hc hcn h
    have hg : 0 < Int.gcd a b := Nat.pos_of_ne_zero
      (fun hh => ha.ne' (Int.gcd_eq_zero_iff.mp hh).1)
    obtain ⟨g, a', b', hg, hab, haa, hbb⟩ := Int.exists_gcd_one' hg
    have hgz : (0 : ℤ) < g := by exact_mod_cast hg
    have ha' : 0 < a' := by
      rw [haa] at ha
      exact pos_of_mul_pos_left ha hgz.le
    have hb' : 0 < b' := by
      rw [hbb] at hb
      exact pos_of_mul_pos_left hb hgz.le
    have hfac : c ^ 2 = ((g : ℤ) ^ 2) ^ 2 *
        ((a' ^ 2 + b' ^ 2) ^ 2 + (a' * b') ^ 2) := by
      rw [← show (a ^ 2 + b ^ 2) ^ 2 + (a * b) ^ 2 = c ^ 2 by
        simpa [PythagoreanTriple, pow_two] using h, haa, hbb]
      ring
    obtain ⟨c', hcc, hc'2⟩ := split_square (by positivity) hfac
    have hc' : 0 < c' := by
      rw [hcc] at hc
      exact pos_of_mul_pos_right hc (by positivity)
    have hle : c' ≤ c := by
      rw [hcc]
      exact le_mul_of_one_le_left hc'.le (by nlinarith only [hgz])
    have hnorm : PythagoreanTriple (a' ^ 2 + b' ^ 2) (a' * b') c' := by
      simpa [PythagoreanTriple, pow_two] using hc'2.symm
    obtain ⟨r, s, x, hr, hs, hx, hxc, hsol⟩ := descend_primitive ha' hb' hc'
      (Int.isCoprime_iff_gcd_eq_one.mpr hab) hnorm
    have hxn : x.natAbs < n := by
      rw [← hcn]
      exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hx.le (hxc.trans_le hle)
    exact ih x.natAbs hxn r s x hr hs hx rfl hsol

/-- Barbara's Proposition 1, expressed as the Pythagorean-triple obstruction. -/
theorem no_sum_square_triple {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ¬ PythagoreanTriple (a ^ 2 + b ^ 2) (a * b) c :=
  no_solution_of_height c.natAbs a b c ha hb hc rfl

#print axioms no_sum_square_triple

private theorem no_difference_primitive {a b c : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hab : IsCoprime a b) (hneq : a ^ 2 ≠ b ^ 2)
    (h : PythagoreanTriple (a ^ 2 - b ^ 2) c (a * b)) : False := by
  let d := Int.gcd (a ^ 2 - b ^ 2) c
  have hud := (coprime_sq_sub_mul hab).isUnit_of_dvd'
    (Int.gcd_dvd_left (a ^ 2 - b ^ 2) c) h.gcd_dvd
  have hd : d = 1 := by
    rcases Int.isUnit_iff.mp hud with h1 | h2
    · exact_mod_cast h1
    · omega
  obtain ⟨p, q, hlegs, hsum, _, hpar⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨h, hd⟩
  have habsum : a * b = p ^ 2 + q ^ 2 := hsum.resolve_right (by
    intro hn
    have hh := mul_pos ha hb
    nlinarith only [hn, hh, sq_nonneg p, sq_nonneg q])
  have habodd : (a * b) % 2 = 1 := by
    rw [habsum, Int.add_emod, sq_mod_two, sq_mod_two]
    rcases hpar with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> norm_num [hp, hq]
  have haodd : a % 2 = 1 := by
    rw [Int.mul_emod] at habodd
    rcases Int.emod_two_eq_zero_or_one a with h0 | h1
    · simp [h0] at habodd
    · exact h1
  have hbodd : b % 2 = 1 := by
    rw [Int.mul_emod] at habodd
    rcases Int.emod_two_eq_zero_or_one b with h0 | h1
    · simp [h0] at habodd
    · exact h1
  have hdiff : a ^ 2 - b ^ 2 = 2 * p * q := by
    rcases hlegs with hh | hh
    · have hparity : (p ^ 2 - q ^ 2) % 2 = 1 := by
        rw [Int.sub_emod, sq_mod_two, sq_mod_two]
        rcases hpar with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> norm_num [hp, hq]
      rw [← hh.1, Int.sub_emod, sq_mod_two, sq_mod_two, haodd, hbodd] at hparity
      norm_num at hparity
    · exact hh.1
  have hpq : p * q ≠ 0 := by
    intro hzero
    apply hneq
    nlinarith only [hzero, hdiff]
  have hp : 0 < |p| := abs_pos.mpr (fun hp => hpq (by simp [hp]))
  have hq : 0 < |q| := abs_pos.mpr (fun hq => hpq (by simp [hq]))
  have hc : 0 < a ^ 2 - p * q := by
    nlinarith only [hdiff, sq_pos_of_pos ha, sq_nonneg b]
  apply no_sum_square_triple hp hq hc
  change (|p| ^ 2 + |q| ^ 2) * (|p| ^ 2 + |q| ^ 2) + (|p| * |q|) * (|p| * |q|) =
    (a ^ 2 - p * q) * (a ^ 2 - p * q)
  rw [sq_abs, sq_abs, ← abs_mul, ← pow_two (|p * q|), sq_abs, ← habsum]
  linear_combination -(a ^ 2) * hdiff

/-- Barbara's corollary excludes (a^4+b^4+c^2=3a^2b^2) for distinct positive (a,b). -/
theorem quartic_difference_impossible {a b c : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hneq : a ^ 2 ≠ b ^ 2)
    (h : a ^ 4 + b ^ 4 + c ^ 2 = 3 * a ^ 2 * b ^ 2) : False := by
  have hg : 0 < Int.gcd a b := Nat.pos_of_ne_zero
    (fun hh => ha.ne' (Int.gcd_eq_zero_iff.mp hh).1)
  obtain ⟨g, a', b', hg, hab, haa, hbb⟩ := Int.exists_gcd_one' hg
  have hgz : (0 : ℤ) < g := by exact_mod_cast hg
  have ha' : 0 < a' := by
    rw [haa] at ha
    exact pos_of_mul_pos_left ha hgz.le
  have hb' : 0 < b' := by
    rw [hbb] at hb
    exact pos_of_mul_pos_left hb hgz.le
  have hneq' : a' ^ 2 ≠ b' ^ 2 := by
    intro hsq
    apply hneq
    rw [haa, hbb]
    linear_combination (g : ℤ) ^ 2 * hsq
  have hfac : c ^ 2 = ((g : ℤ) ^ 2) ^ 2 *
      ((a' * b') ^ 2 - (a' ^ 2 - b' ^ 2) ^ 2) := by
    rw [haa, hbb] at h
    linear_combination h
  obtain ⟨c', _, hc'⟩ := split_square (by positivity) hfac
  exact no_difference_primitive (c := c') ha' hb' (Int.isCoprime_iff_gcd_eq_one.mpr hab) hneq'
    (by unfold PythagoreanTriple; linear_combination hc')

private theorem sq_not_prime_mul_sq {p a b : ℤ} (hp : Prime p) (hb : b ≠ 0) :
    a ^ 2 ≠ p * b ^ 2 := by
  intro heq
  have hg : 0 < Int.gcd a b := Nat.pos_of_ne_zero
    (fun h => hb (Int.gcd_eq_zero_iff.mp h).2)
  obtain ⟨g, a', b', hg, hab, haa, hbb⟩ := Int.exists_gcd_one' hg
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have heq' : a' ^ 2 = p * b' ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hg0)
    rw [haa, hbb] at heq
    linear_combination heq
  have hda : p ∣ a' := hp.dvd_of_dvd_pow ⟨b' ^ 2, heq'⟩
  obtain ⟨k, hk⟩ := hda
  have hb' : b' ^ 2 = p * k ^ 2 := by
    apply mul_left_cancel₀ hp.ne_zero
    rw [hk] at heq'
    linear_combination -heq'
  have hdb : p ∣ b' := hp.dvd_of_dvd_pow ⟨k ^ 2, hb'⟩
  exact hp.not_isUnit ((Int.isCoprime_iff_gcd_eq_one.mpr hab).isUnit_of_dvd' ⟨k, hk⟩ hdb)

/-- An integral point on the line through one side of an integer square
cannot have integer distances to both opposite corners. -/
theorem no_integer_edge_point {L y a b : ℤ} (hL : 0 < L)
    (ha : a ^ 2 = L ^ 2 + y ^ 2) (hb : b ^ 2 = L ^ 2 + (L - y) ^ 2) : False := by
  have hapos : 0 < |a| := abs_pos.mpr (by
    intro h
    rw [h] at ha
    nlinarith only [ha, sq_pos_of_pos hL, sq_nonneg y])
  have hbpos : 0 < |b| := abs_pos.mpr (by
    intro h
    rw [h] at hb
    nlinarith only [hb, sq_pos_of_pos hL, sq_nonneg (L - y)])
  have hneq : |a| ^ 2 ≠ |b| ^ 2 := by
    rw [sq_abs, sq_abs]
    intro heq
    have hmul : L * (2 * y - L) = 0 := by linear_combination heq - ha + hb
    have hy : 2 * y = L := by
      have hh := (mul_eq_zero.mp hmul).resolve_left hL.ne'
      omega
    apply sq_not_prime_mul_sq (by norm_num : Prime (5 : ℤ)) (show y ≠ 0 by omega)
    rw [← hy] at ha
    nlinarith only [ha]
  apply quartic_difference_impossible hapos hbpos (c := L ^ 2 + L * y - y ^ 2) hneq
  have hfour (k : ℤ) : |k| ^ 4 = (k ^ 2) ^ 2 := by
    calc
      |k| ^ 4 = (|k| ^ 2) ^ 2 := by ring
      _ = (k ^ 2) ^ 2 := by rw [sq_abs]
  rw [hfour a, hfour b, sq_abs, sq_abs, ha, hb]
  ring

#print axioms quartic_difference_impossible
#print axioms no_integer_edge_point

private theorem clear_denominator (q : ℚ) {D : ℕ} (hD : q.den ∣ D) :
    ∃ k : ℤ, (k : ℚ) = (D : ℚ) * q := by
  obtain ⟨m, rfl⟩ := hD
  have hn : (q.den : ℚ) * q = q.num := by
    conv_lhs => arg 2; rw [← Rat.num_div_den q]
    field_simp
  refine ⟨(m : ℤ) * q.num, ?_⟩
  push_cast
  rw [← hn]
  ring

/-- Rational coordinates on the line through any side of the unit square
cannot have rational distances to both opposite corners. -/
theorem no_rational_edge_point {y a b : ℚ}
    (ha : a ^ 2 = 1 + y ^ 2) (hb : b ^ 2 = 1 + (1 - y) ^ 2) : False := by
  let D := y.den * a.den * b.den
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos y.den_pos a.den_pos) b.den_pos
  obtain ⟨Y, hY⟩ := clear_denominator y (D := D) ⟨a.den * b.den, by dsimp [D]; ring⟩
  obtain ⟨A, hA⟩ := clear_denominator a (D := D) ⟨y.den * b.den, by dsimp [D]; ring⟩
  obtain ⟨B, hB⟩ := clear_denominator b (D := D) ⟨y.den * a.den, by dsimp [D]; ring⟩
  apply no_integer_edge_point (L := (D : ℤ)) (y := Y) (a := A) (b := B)
  · exact_mod_cast hD
  · have hh : (A : ℚ) ^ 2 = (D : ℚ) ^ 2 + (Y : ℚ) ^ 2 := by
      rw [hA, hY]
      linear_combination (D : ℚ) ^ 2 * ha
    exact_mod_cast hh
  · have hh : (B : ℚ) ^ 2 = (D : ℚ) ^ 2 + ((D : ℚ) - (Y : ℚ)) ^ 2 := by
      rw [hB, hY]
      linear_combination (D : ℚ) ^ 2 * hb
    exact_mod_cast hh

/-- In a signed integer four-distance model, the point lies on none of the
four lines containing sides. The conclusion needs no position or convexity hypothesis. -/
theorem avoid_all_square_side_lines {L x y a b c d : ℤ} (hL : 0 < L)
    (ha : a ^ 2 = x ^ 2 + y ^ 2) (hb : b ^ 2 = (L - x) ^ 2 + y ^ 2)
    (hc : c ^ 2 = (L - x) ^ 2 + (L - y) ^ 2) (hd : d ^ 2 = x ^ 2 + (L - y) ^ 2) :
    x ≠ 0 ∧ x ≠ L ∧ y ≠ 0 ∧ y ≠ L := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hx
    subst x
    exact no_integer_edge_point hL (by simpa using hb) (by simpa using hc)
  · intro hx
    subst x
    exact no_integer_edge_point hL ha hd
  · intro hy
    subst y
    exact no_integer_edge_point hL (by simpa [add_comm] using hd)
      (by simpa [add_comm] using hc)
  · intro hy
    subst y
    exact no_integer_edge_point hL (by simpa [add_comm] using ha)
      (by simpa [add_comm] using hb)

#print axioms no_rational_edge_point
#print axioms avoid_all_square_side_lines

private theorem quartic_reconstruction {a b c d e : ℤ}
    (hbalance : a ^ 2 + c ^ 2 = b ^ 2 + d ^ 2)
    (hquartic : 2 * e ^ 4 + a ^ 4 + 2 * b ^ 4 + c ^ 4 =
      2 * (a ^ 2 + c ^ 2) * e ^ 2 + 2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2) :
    let X := e ^ 2 + a ^ 2 - b ^ 2
    let Y := e ^ 2 + b ^ 2 - c ^ 2
    (2 * e * a) ^ 2 = X ^ 2 + Y ^ 2 ∧
      (2 * e * b) ^ 2 = (2 * e ^ 2 - X) ^ 2 + Y ^ 2 ∧
      (2 * e * c) ^ 2 = (2 * e ^ 2 - X) ^ 2 + (2 * e ^ 2 - Y) ^ 2 ∧
      (2 * e * d) ^ 2 = X ^ 2 + (2 * e ^ 2 - Y) ^ 2 := by
  let X := e ^ 2 + a ^ 2 - b ^ 2
  let Y := e ^ 2 + b ^ 2 - c ^ 2
  have ha : (2 * e * a) ^ 2 = X ^ 2 + Y ^ 2 := by
    dsimp [X, Y]
    linear_combination -hquartic
  have hb : (2 * e * b) ^ 2 = (2 * e ^ 2 - X) ^ 2 + Y ^ 2 := by
    dsimp [X, Y] at ha ⊢
    linear_combination ha
  have hc : (2 * e * c) ^ 2 = (2 * e ^ 2 - X) ^ 2 + (2 * e ^ 2 - Y) ^ 2 := by
    dsimp [X, Y] at ha ⊢
    linear_combination ha
  have hd : (2 * e * d) ^ 2 = X ^ 2 + (2 * e ^ 2 - Y) ^ 2 := by
    dsimp [X, Y] at ha ⊢
    linear_combination ha - 4 * e ^ 2 * hbalance
  exact ⟨ha, hb, hc, hd⟩

/-- Apply the line obstruction directly to the quartic and balancing equations
in the project's canonical midsquare statement. The two reconstructed
coordinates have each been multiplied by (2e). -/
theorem quartic_avoids_square_side_lines {a b c d e : ℤ} (he : 0 < e)
    (hbalance : a ^ 2 + c ^ 2 = b ^ 2 + d ^ 2)
    (hquartic : 2 * e ^ 4 + a ^ 4 + 2 * b ^ 4 + c ^ 4 =
      2 * (a ^ 2 + c ^ 2) * e ^ 2 + 2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2) :
    let X := e ^ 2 + a ^ 2 - b ^ 2
    let Y := e ^ 2 + b ^ 2 - c ^ 2
    X ≠ 0 ∧ X ≠ 2 * e ^ 2 ∧ Y ≠ 0 ∧ Y ≠ 2 * e ^ 2 := by
  obtain ⟨ha, hb, hc, hd⟩ := quartic_reconstruction hbalance hquartic
  exact avoid_all_square_side_lines (by positivity) ha hb hc hd

#print axioms quartic_avoids_square_side_lines

/-- For four integral distances the reconstructed point is never on the
circumcircle. This is the squared algebra behind the cyclic Ptolemy relation. -/
theorem avoid_square_circumcircle {L x y a b c d : ℤ} (hL : 0 < L)
    (ha : a ^ 2 = x ^ 2 + y ^ 2) (hb : b ^ 2 = (L - x) ^ 2 + y ^ 2)
    (hc : c ^ 2 = (L - x) ^ 2 + (L - y) ^ 2) (hd : d ^ 2 = x ^ 2 + (L - y) ^ 2) :
    x ^ 2 + y ^ 2 ≠ L * (x + y) := by
  intro hcircle
  have hb0 : b ≠ 0 := by
    intro hz
    have hx := (avoid_all_square_side_lines hL ha hb hc hd).2.1
    rw [hz] at hb
    nlinarith only [hb, sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hx)), sq_nonneg y]
  have hA : a ^ 2 = L * (x + y) := ha.trans hcircle
  have hB : b ^ 2 = L ^ 2 - L * (x - y) := by
    linear_combination hb + hcircle
  have hC : c ^ 2 = L * (2 * L - x - y) := by
    linear_combination hc + hcircle
  have hAC : (a * c) ^ 2 = (L * (x - y)) ^ 2 := by
    rw [mul_pow a c, hA, hC]
    linear_combination -2 * L ^ 2 * hcircle
  have hsum : a ^ 2 + c ^ 2 = 2 * L ^ 2 := by
    linear_combination hA + hC
  have hz : (a * c - L * (x - y)) * (a * c + L * (x - y)) = 0 := by
    linear_combination hAC
  rcases mul_eq_zero.mp hz with h | h
  · apply sq_not_prime_mul_sq (by norm_num : Prime (2 : ℤ)) hb0 (a := a - c)
    linear_combination hsum - 2 * hB - 2 * h
  · apply sq_not_prime_mul_sq (by norm_num : Prime (2 : ℤ)) hb0 (a := a + c)
    linear_combination hsum - 2 * hB + 2 * h

#print axioms avoid_square_circumcircle

/-- The nondegenerate signed-disk hypotheses reduce to one strict disk
inequality and the four squared distance equations. -/
def SignedDiskFourDistance : Prop :=
  ∃ L x y a b c d : ℤ,
    0 < L ∧ x ^ 2 + y ^ 2 < L * (x + y) ∧
      (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d) ∧
      a ^ 2 = x ^ 2 + y ^ 2 ∧ b ^ 2 = (L - x) ^ 2 + y ^ 2 ∧
      c ^ 2 = (L - x) ^ 2 + (L - y) ^ 2 ∧ d ^ 2 = x ^ 2 + (L - y) ^ 2

private theorem triangle_from_coordinates {L x y a b : ℤ}
    (hL : 0 < L) (hy : y ≠ 0) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ^ 2 = x ^ 2 + y ^ 2) (hb : b ^ 2 = (L - x) ^ 2 + y ^ 2) :
    L < a + b ∧ b < a + L ∧ a < b + L := by
  let T := a ^ 2 + b ^ 2 - L ^ 2
  have heq : (2 * a * b) ^ 2 - T ^ 2 = 4 * L ^ 2 * y ^ 2 := by
    dsimp [T]
    rw [show (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 by ring, ha, hb]
    ring
  have hpos : 0 < 4 * L ^ 2 * y ^ 2 :=
    mul_pos (mul_pos (by decide) (sq_pos_of_pos hL)) (sq_pos_of_ne_zero hy)
  have hAbs : |T| < 2 * a * b := (sq_lt_sq₀ (abs_nonneg T) (by positivity)).mp
    (by rw [sq_abs]; linarith only [heq, hpos])
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hAbs
  have hsum : L < a + b := (sq_lt_sq₀ hL.le (by positivity)).mp (by
    dsimp [T] at hlo
    nlinarith only [hlo])
  have hdiff : |a - b| < L := (sq_lt_sq₀ (abs_nonneg _) hL.le).mp (by
    rw [sq_abs]
    dsimp [T] at hhi
    nlinarith only [hhi])
  obtain ⟨hlo', hhi'⟩ := abs_lt.mp hdiff
  exact ⟨hsum, by omega, by omega⟩

/-- Exact normal form of the canonical midsquare assertion after removing the
redundant separate edge exclusions. Coordinates are signed. -/
theorem signed_disk_normal_form :
    (type_of% @OMA.S_mse_4806891.main) ↔ SignedDiskFourDistance := by
  constructor
  · rintro ⟨a, b, c, d, e, ⟨_, hba, hab⟩, _, hbalance, hroot, hquartic⟩
    have he : (0 : ℤ) < (e : ℤ) := by omega
    let ae : ℤ := a
    let be : ℤ := b
    let ce : ℤ := c
    let de : ℤ := d
    let ee : ℤ := e
    let L := 2 * ee ^ 2
    let X := ee ^ 2 + ae ^ 2 - be ^ 2
    let Y := ee ^ 2 + be ^ 2 - ce ^ 2
    have hbal : ae ^ 2 + ce ^ 2 = be ^ 2 + de ^ 2 := by
      dsimp [ae, be, ce, de]
      exact_mod_cast hbalance
    have hquart : 2 * ee ^ 4 + ae ^ 4 + 2 * be ^ 4 + ce ^ 4 =
        2 * (ae ^ 2 + ce ^ 2) * ee ^ 2 + 2 * ae ^ 2 * be ^ 2 + 2 * be ^ 2 * ce ^ 2 := by
      dsimp [ae, be, ce, ee]
      exact_mod_cast hquartic
    have hroot' : ae ^ 2 + ce ^ 2 ≤ 2 * ee ^ 2 := by
      dsimp [ae, ce, ee]
      exact_mod_cast hroot
    have hL : 0 < L := by dsimp [L, ee]; positivity
    obtain ⟨ha', hb', hc', hd'⟩ := quartic_reconstruction hbal hquart
    change (2 * ee * ae) ^ 2 = X ^ 2 + Y ^ 2 at ha'
    have hdis : X ^ 2 + Y ^ 2 - L * (X + Y) =
        2 * ee ^ 2 * (ae ^ 2 + ce ^ 2 - 2 * ee ^ 2) := by
      dsimp [X, Y, L] at ha' ⊢
      linear_combination -ha'
    have hD : X ^ 2 + Y ^ 2 ≤ L * (X + Y) := by
      have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * ee ^ 2 by positivity)
        (sub_nonpos.mpr hroot')
      linarith only [hdis, hh]
    refine ⟨L, X, Y, 2 * ee * ae, 2 * ee * be, 2 * ee * ce, 2 * ee * de,
      hL, lt_of_le_of_ne hD (avoid_square_circumcircle hL ha' hb' hc' hd'),
      ⟨by positivity, by positivity, by positivity, by positivity⟩, ha', hb', hc', hd'⟩
  · rintro ⟨L, x, y, a, b, c, d, hL, hD, ⟨ha0, hb0, hc0, hd0⟩, ha, hb, hc, hd⟩
    obtain ⟨_, _, hy0, hyL⟩ := avoid_all_square_side_lines hL ha hb hc hd
    have htab := triangle_from_coordinates hL hy0 ha0 hb0 ha hb
    have htcd : L < c + d ∧ d < c + L ∧ c < d + L :=
      triangle_from_coordinates (x := L - x) hL (sub_ne_zero.mpr (Ne.symm hyL)) hc0 hd0
        hc (by simpa using hd)
    have hbal : a ^ 2 + c ^ 2 = b ^ 2 + d ^ 2 := by
      linear_combination ha + hc - hb - hd
    have hroot : a ^ 2 + c ^ 2 ≤ 2 * L ^ 2 := by
      rw [ha, hc]
      nlinarith only [hD]
    have hX : L ^ 2 + a ^ 2 - b ^ 2 = 2 * L * x := by
      linear_combination ha - hb
    have hY : L ^ 2 + b ^ 2 - c ^ 2 = 2 * L * y := by
      linear_combination hb - hc
    have hSq : (L ^ 2 + a ^ 2 - b ^ 2) ^ 2 + (L ^ 2 + b ^ 2 - c ^ 2) ^ 2 =
        4 * L ^ 2 * a ^ 2 := by
      rw [hX, hY]
      linear_combination -(4 * L ^ 2) * ha
    have hquart : 2 * L ^ 4 + a ^ 4 + 2 * b ^ 4 + c ^ 4 =
        2 * (a ^ 2 + c ^ 2) * L ^ 2 + 2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 := by
      linear_combination hSq
    lift L to ℕ using hL.le
    lift a to ℕ using ha0
    lift b to ℕ using hb0
    lift c to ℕ using hc0
    lift d to ℕ using hd0
    refine ⟨a, b, c, d, L, ?_, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast htab
    · exact_mod_cast htcd
    · exact_mod_cast hbal
    · exact_mod_cast hroot
    · exact_mod_cast hquart

#print axioms signed_disk_normal_form

end BarbaraMidsquare

