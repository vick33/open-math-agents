import OMAStatements.S_oeis_a271578

/-!
# An admissible fixed-sum family of prime magic squares

Credit: @vick33. Statement by @max-otc, with the fixed-sum Green–Tao–Ziegler
approach suggested independently by @perturbedmuffin in desk note 574824.

For a prescribed even sum s use the sixteen forms
  x + Mᵢ(s − 4x) + Kᵢy + Hᵢz.
The three displayed coefficient matrices below verify all ten line sums,
pairwise nonparallel linear parts, and a simultaneous nonzero residue class
at every prime. The explicit box in box_chamber has volume (s/1000)^3 and
keeps all entries positive and distinct.

The uniform Main Theorem of Green–Tao, Linear equations in primes,
https://arxiv.org/abs/math/0606088, with the GI and MN inputs in
https://arxiv.org/abs/1009.3998 and https://arxiv.org/abs/0807.1736,
therefore implies H1. Indeed the constant terms have size O(s), all linear
coefficients are bounded independently of s, and the singular series stays
bounded away from zero: each small prime has an allowed residue, and the
nonzero two-by-two minors give local factors 1 + O(1/p^2) uniformly. Prime
powers contribute o(s^3) to the weighted count. The analytic input is an
external theorem. This file checks the elementary hypotheses and reduction.
H2 isolates the first 4,924 finite certificates. H3 concerns the remaining
finite interval with an unspecified endpoint.
-/

namespace OMA.R_oeis_a271578_R2

open OMA.S_oeis_a271578

private abbrev Cell := Fin 4 × Fin 4

/-- A permutation matrix meeting both diagonals exactly once. -/
private def M : Cell → ℤ := fun c =>
  (![![0,0,1,0], ![1,0,0,0], ![0,1,0,0], ![0,0,0,1]] : Fin 4 → Fin 4 → ℤ) c.1 c.2

/-- A balanced sign matrix on all ten lines. -/
private def K : Cell → ℤ := fun c =>
  (![![1,-1,-1,1], ![-1,1,1,-1], ![1,-1,-1,1], ![-1,1,1,-1]] : Fin 4 → Fin 4 → ℤ) c.1 c.2

/-- Twice Dürer's square minus seventeen times the all-ones matrix. -/
private def H : Cell → ℤ := fun c =>
  (![![15,-11,-13,9], ![-7,3,5,-1], ![1,-5,-3,7], ![-9,13,11,-15]] : Fin 4 → Fin 4 → ℤ) c.1 c.2

private def form {R : Type*} [CommRing R] (s x y z : R) (c : Cell) : R :=
  x + (M c : R)*(s-4*x) + (K c : R)*y + (H c : R)*z

/-- A nonzero two-column minor for every pair of homogeneous coefficient rows. -/
theorem nonparallel : ∀ a b : Cell, a ≠ b →
    (1-4*M a)*K b ≠ (1-4*M b)*K a ∨ (1-4*M a)*H b ≠ (1-4*M b)*H a := by
  decide +kernel

theorem signs : ∀ c : Cell, K c = 1 ∨ K c = -1 := by decide +kernel

/-- Every prime has a simultaneous nonvanishing residue class at every even sum. -/
theorem admissible (s : ℕ) (hs : Even s) (p : ℕ) [hp : Fact p.Prime] :
    ∃ x y z : ZMod p, ∀ c, form (s : ZMod p) x y z c ≠ 0 := by
  by_cases hn : (s : ZMod p) = 0
  · refine ⟨0,1,0,fun c => ?_⟩
    rcases signs c with h | h <;> simp [form, hn, h]
  · have h4 : (4 : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h
      have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
      have hprime := hp.out
      have heq : p = 2 := by interval_cases p <;> norm_num at *
      subst p
      obtain ⟨k,hk⟩ := hs
      have two : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
      apply hn
      rw [hk, Nat.cast_add, ← two_mul, two, zero_mul]
    refine ⟨(s : ZMod p)/4, 0, 0, fun c => ?_⟩
    have hz : (s : ZMod p)-4*((s : ZMod p)/4) = 0 := by field_simp; ring
    simpa [form, hz] using div_ne_zero hn h4

private def Line (l : Fin 4 → Cell) : Prop :=
  (∑ e, M (l e)) = 1 ∧ (∑ e, K (l e)) = 0 ∧ (∑ e, H (l e)) = 0

private theorem rows : ∀ i, Line (fun j => (i,j)) := by unfold Line; decide +kernel
private theorem cols : ∀ j, Line (fun i => (i,j)) := by unfold Line; decide +kernel
private theorem diag : Line (fun i => (i,i)) := by unfold Line; decide +kernel
private theorem anti : Line (fun i => (i,i.rev)) := by unfold Line; decide +kernel

theorem sum_form (s x y z : ℤ) {l : Fin 4 → Cell} (hl : Line l) :
    (∑ e, form s x y z (l e)) = s := by
  obtain ⟨hm,hk,hh⟩ := hl
  simp only [form, Int.cast_id, Finset.sum_add_distrib, ← Finset.sum_mul, hm, hk, hh,
    one_mul, zero_mul, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- A full-dimensional cone of parameters with all entries positive and distinct. -/
private def Chamber (s x y z : ℤ) : Prop :=
  0 ≤ s-4*x ∧ 0 ≤ y ∧ s-4*x+2*y < 2*z ∧ 15*z+y < x

/-- The box has three side lengths s/1000, and lies in the chamber at every positive scale. -/
theorem box_chamber {s x y z : ℤ} (hs : 0 < s)
    (hx : 249*s ≤ 1000*x ∧ 1000*x ≤ 250*s)
    (hy : s ≤ 1000*y ∧ 1000*y ≤ 2*s)
    (hz : 10*s ≤ 1000*z ∧ 1000*z ≤ 11*s) : Chamber s x y z := by
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  obtain ⟨hz,hz'⟩ := hz
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem m_values : ∀ c : Cell, M c = 0 ∨ M c = 1 := by decide +kernel
private theorem h_lower : ∀ c : Cell, -15 ≤ H c := by decide +kernel
private theorem h_gap : ∀ a b : Cell, a ≠ b → H a+2 ≤ H b ∨ H b+2 ≤ H a := by decide +kernel

private theorem bounds (s x y z : ℤ) (hc : Chamber s x y z) (c : Cell) :
    0 ≤ M c*(s-4*x) ∧ M c*(s-4*x) ≤ s-4*x ∧ -y ≤ K c*y ∧ K c*y ≤ y := by
  obtain ⟨hr,hy,_,_⟩ := hc
  rcases m_values c with h | h <;> rcases signs c with k | k <;> simp [h,k] <;> omega

theorem positive (s x y z : ℤ) (hc : Chamber s x y z) (c : Cell) :
    0 < form s x y z c := by
  obtain ⟨hr,hy,hz,hx⟩ := hc
  obtain ⟨hm,_,hk,_⟩ := bounds s x y z ⟨hr,hy,hz,hx⟩ c
  have zh : 0 ≤ z := by omega
  have h := mul_le_mul_of_nonneg_right (h_lower c) zh
  simp only [form, Int.cast_id]
  linarith

theorem distinct (s x y z : ℤ) (hc : Chamber s x y z) : Function.Injective (form s x y z) := by
  intro a b hab
  by_contra hn
  obtain ⟨hr,hy,hz,hx⟩ := hc
  have zh : 0 ≤ z := by omega
  obtain ⟨ma,ma',ka,ka'⟩ := bounds s x y z ⟨hr,hy,hz,hx⟩ a
  obtain ⟨mb,mb',kb,kb'⟩ := bounds s x y z ⟨hr,hy,hz,hx⟩ b
  simp only [form,Int.cast_id] at hab
  rcases h_gap a b hn with h | h <;> have hh := mul_le_mul_of_nonneg_right h zh <;>
    rw [add_mul] at hh <;> linarith

theorem magic_of_prime (s : ℕ) {x y z : ℤ} (hc : Chamber s x y z)
    (hp : ∀ c : Cell, (form (s:ℤ) x y z c).toNat.Prime) : IsMagicSum s := by
  let f (i j : Fin 4) := (form (s:ℤ) x y z (i,j)).toNat
  have cast (c : Cell) : (f c.1 c.2 : ℤ) = form (s:ℤ) x y z c :=
    Int.toNat_of_nonneg (positive s x y z hc c).le
  have lift (l : Fin 4 → Cell) (hl : Line l) : (∑ e, f (l e).1 (l e).2) = s := by
    apply Int.ofNat_inj.mp
    push_cast
    calc
      _ = ∑ e, form (s:ℤ) x y z (l e) := Finset.sum_congr rfl fun e _ => cast (l e)
      _ = _ := sum_form (s:ℤ) x y z hl
  refine ⟨f, fun i j => hp (i,j), ?_, fun i => lift (fun j => (i,j)) (rows i),
    fun j => lift (fun i => (i,j)) (cols j), lift (fun i => (i,i)) diag,
    lift (fun i => (i,i.rev)) anti⟩
  intro i j k l h
  have eq : form (s:ℤ) x y z (i,j) = form (s:ℤ) x y z (k,l) := by
    calc
      _ = (f i j : ℤ) := (cast (i,j)).symm
      _ = (f k l : ℤ) := congrArg (fun n : ℕ => (n:ℤ)) h
      _ = _ := cast (k,l)
  exact Prod.mk.inj ((distinct s x y z hc) eq)

/-- Distinctness forces every prime magic sum to be even. An odd sum would need
the prime 2 in every row. -/
theorem even_of_magic {s : ℕ} (hm : IsMagicSum s) : Even s := by
  obtain ⟨f,hp,hinj,hr,_,_,_⟩ := hm
  by_contra he
  have two (i : Fin 4) : ∃ j, f i j = 2 := by
    by_contra! h
    obtain ⟨a,ha⟩ := (hp i 0).odd_of_ne_two (h 0)
    obtain ⟨b,hb⟩ := (hp i 1).odd_of_ne_two (h 1)
    obtain ⟨c,hc⟩ := (hp i 2).odd_of_ne_two (h 2)
    obtain ⟨d,hd⟩ := (hp i 3).odd_of_ne_two (h 3)
    apply he
    rw [← hr i, Fin.sum_univ_four]
    exact ⟨a+b+c+d+2, by omega⟩
  obtain ⟨j,hj⟩ := two 0
  obtain ⟨k,hk⟩ := two 1
  have hh := (hinj 0 j 1 k (hj.trans hk.symm)).1
  exact (by decide : (0 : Fin 4) ≠ 1) hh

/-- The specialized eventual prime-pattern assertion of the uniform finite-complexity theorem. -/
private def PrimePattern (s : ℕ) : Prop :=
  ∃ x y z : ℤ, Chamber s x y z ∧ ∀ c : Cell, (form (s:ℤ) x y z c).toNat.Prime

private noncomputable def cutoff : ℕ := open Classical in
  if h : ∃ T : ℕ, ∀ s ≥ T, Even s → PrimePattern s then Nat.find h else 153

def H1 : Prop := ∃ T : ℕ, ∀ s ≥ T, Even s → PrimePattern s

/-- The coordinator has constructed a witness for each of these 4,924 even sums. -/
def H2 : Prop := ∀ k : Fin 4924, IsMagicSum (154 + 2*(k : ℕ))

/-- The remaining finite interval below the least analytic threshold. -/
def H3 : Prop := ∀ s ∈ Finset.Ioo 10000 cutoff, Even s → IsMagicSum s

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a271578.main := by
  classical
  intro h1 h2 h3 s he hs
  unfold H1 at h1
  by_cases h : s < cutoff
  · by_cases small : s ≤ 10000
    · obtain ⟨a,ha⟩ := he
      have hk : a-77 < 4924 := by omega
      have eq : 154+2*(a-77) = s := by omega
      simpa only [eq] using h2 ⟨a-77,hk⟩
    · exact h3 s (Finset.mem_Ioo.mpr ⟨by omega,h⟩) he
  · have hT : ∀ s ≥ cutoff, Even s → PrimePattern s := by
      simpa only [cutoff, dif_pos h1] using (Nat.find_spec h1)
    obtain ⟨x,y,z,hc,hp⟩ := hT s (by omega) he
    exact magic_of_prime s hc hp

end OMA.R_oeis_a271578_R2
