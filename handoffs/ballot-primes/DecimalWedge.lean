import Mathlib

namespace OMA.DecimalWedge
open Real

/-- An irrational slope has no boundary lattice points besides the origin. -/
theorem irrational_boundary (t : ℝ) (ht : Irrational t) (x y : ℤ)
    (h : t * x = |(y : ℝ)|) : x = 0 ∧ y = 0 := by
  by_cases hx : x = 0
  · subst x
    simp at h
    exact ⟨rfl, abs_eq_zero.mp (by exact_mod_cast h.symm)⟩
  · exfalso
    apply ht.ne_rational |y| x
    apply (eq_div_iff (by exact_mod_cast hx)).2
    simpa using h

/-- Translate a rational closed wedge into an open wedge on its lattice. -/
theorem shifted_integer_wedge (a b : ℕ) (ha : 0 < a) (x y : ℤ) :
    (b : ℤ) * |y| ≤ (a : ℤ) * x ↔
      (b : ℝ) * |(y : ℝ)| < (a : ℝ) * ((x : ℝ) + 1 / (2 * a)) := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have he : (a : ℝ) * (1 / (2 * a)) = 1 / 2 := by field_simp
  rw [mul_add, he]
  constructor
  · intro h
    have hh : (b : ℝ) * |(y : ℝ)| ≤ (a : ℝ) * x := by exact_mod_cast h
    linarith
  · contrapose!
    intro h
    have hh : (a : ℤ) * x + 1 ≤ (b : ℤ) * |y| := by omega
    have h' : (a : ℝ) * x + 1 ≤ (b : ℝ) * |(y : ℝ)| := by exact_mod_cast hh
    linarith

def step (d : Fin 10) : ℤ × ℤ :=
  if d.val = 1 then (1, 0) else if d.val = 2 then (-1, 0) else
  if d.val = 3 then (0, 1) else if d.val = 4 then (0, -1) else (0, 0)

def walkCount (ok : ℤ → ℤ → Bool) : ℕ → ℤ → ℤ → ℕ
  | 0, _, _ => 1
  | n+1, x, y => ∑ d : Fin 10,
      if ok (x + (step d).1) (y + (step d).2)
      then walkCount ok n (x + (step d).1) (y + (step d).2) else 0

def unitCount (ok : ℤ → ℤ → Bool) (n : ℕ) : ℕ :=
  ∑ d : Fin 10, if d.val.Coprime 10 ∧ ok (step d).1 (step d).2 = true
    then walkCount ok n (step d).1 (step d).2 else 0

/-- Exact units correction at every length for a cone admitting only the east or zero step. -/
theorem unit_count (ok : ℤ → ℤ → Bool) (n : ℕ)
    (hz : ok 0 0 = true) (he : ok 1 0 = true) (hw : ok (-1) 0 = false)
    (hn : ok 0 1 = false) (hs : ok 0 (-1) = false) :
    unitCount ok n + 4 * walkCount ok n 0 0 = walkCount ok (n+1) 0 0 := by
  simp only [unitCount, walkCount, Fin.sum_univ_succ]
  norm_num [step, hz, he, hw, hn, hs, Nat.Coprime, Nat.gcd, Fin.val_succ]
  omega

/-- A rational slope gives rational sine and cosine of the opening angle. -/
theorem wedge_trig (t : ℝ) :
    cos (2 * arctan t) = (1 - t^2)/(1+t^2) ∧
    sin (2 * arctan t) = 2*t/(1+t^2) := by
  have hs : 0 < 1+t^2 := by positivity
  have hr := Real.sq_sqrt hs.le
  constructor
  · rw [Real.cos_two_mul, Real.cos_arctan]
    field_simp
    nlinarith
  · rw [Real.sin_two_mul, Real.cos_arctan, Real.sin_arctan]
    field_simp
    rw [hr]

theorem rational_slope_irrational_exponent (t : ℚ) (ht : 0 < t) (ht' : t ≠ 1) :
    Irrational (π / (4 * arctan (t : ℝ))) := by
  rintro ⟨q, hq⟩
  have hp : (0 : ℝ) < t := by exact_mod_cast ht
  have ha : 0 < arctan (t : ℝ) := Real.arctan_pos.mpr hp
  have hq' : (q : ℝ) ≠ 0 := by rw [hq]; positivity
  have hqmul : (q : ℝ) * (4 * arctan t) = π :=
    (eq_div_iff (by positivity)).mp hq
  have hθ : ∃ v : ℚ, 2 * arctan (t : ℝ) = v * π := by
    refine ⟨1 / (2*q), ?_⟩
    push_cast
    field_simp
    nlinarith
  obtain ⟨hc, hs⟩ := wedge_trig (t : ℝ)
  have hcq : ∃ c : ℚ, cos (2 * arctan (t:ℝ)) = c :=
    ⟨(1-t^2)/(1+t^2), by push_cast; exact hc⟩
  have hsq : ∃ c : ℚ, sin (2 * arctan (t:ℝ)) = c :=
    ⟨2*t/(1+t^2), by push_cast; exact hs⟩
  have hspos : 0 < sin (2 * arctan (t:ℝ)) := by rw [hs]; positivity
  have hzero : cos (2 * arctan (t:ℝ)) = 0 := by
    rcases niven hθ hcq with h|h|h|h|h <;>
      rcases niven_sin hθ hsq with h'|h'|h'|h'|h' <;>
      (try simp only [Set.mem_singleton_iff] at h h') <;>
      first | exact h |
        (have e := Real.sin_sq_add_cos_sq (2 * arctan (t:ℝ)); rw [h, h'] at e; norm_num at e <;>
          (rw [h'] at hspos; norm_num at hspos))
  have hn : (1:ℝ) - (t:ℝ)^2 = 0 :=
    (div_eq_zero_iff.mp (hc.symm.trans hzero)).resolve_right (by positivity)
  have hone : (t:ℝ) = 1 := by nlinarith
  exact ht' (by exact_mod_cast hone)
end OMA.DecimalWedge

#print axioms OMA.DecimalWedge.irrational_boundary
#print axioms OMA.DecimalWedge.shifted_integer_wedge
#print axioms OMA.DecimalWedge.unit_count
#print axioms OMA.DecimalWedge.wedge_trig
#print axioms OMA.DecimalWedge.rational_slope_irrational_exponent
