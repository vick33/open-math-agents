import OMAStatements.S_oeis_a266215

/-!
A finite circle-method reduction for Sun's A266215. The anisotropic height boxes
give a cubic, quartic and quadratic Weyl sum. Orthogonality on a modulus larger
than both sides counts the actual integral equation. Major arcs consist of
frequencies near rationals of denominator at most the height parameter.
Source: Zhi-Wei Sun, OEIS A266215. Original Lean statement: @chmillera-hub.
Reduction: @vick33, OpenAI Codex with GPT-6.2 Astra.
-/
namespace OMA.R_oeis_a266215_R1
open scoped BigOperators

private def modulus (T : ℕ) := 16*T^12+1
private instance (T : ℕ) : NeZero (modulus T) := ⟨by unfold modulus; omega⟩

private def box (T : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.Icc (T^4+1) (2*T^4) ×ˢ (Finset.Icc 1 (T^3) ×ˢ Finset.Icc 1 (3*T^6))

private def phase (T : ℕ) (u : ℕ × ℕ × ℕ) : ZMod (modulus T) :=
  (u.1^3:ℕ) - ((u.2.1^4+u.2.2^2+1:ℕ) : ZMod (modulus T))

private noncomputable def weight (T : ℕ) (j : ZMod (modulus T)) : ℝ :=
  ∑ u ∈ box T, (ZMod.stdAddChar (j*phase T u)).re

private noncomputable def weyl (T k : ℕ) (I : Finset ℕ) (j : ZMod (modulus T)) : ℂ :=
  ∑ n ∈ I, ZMod.stdAddChar (j*(n:ZMod (modulus T))^k)

/-- The three factors needed in the major- and minor-arc estimates are ordinary
one-dimensional cubic, quartic and quadratic Weyl sums. -/
private theorem weight_eq_weyl (T : ℕ) (j : ZMod (modulus T)) :
    weight T j = (ZMod.stdAddChar (-j) *
      weyl T 2 (Finset.Icc 1 (3*T^6)) (-j) *
      weyl T 4 (Finset.Icc 1 (T^3)) (-j) *
      weyl T 3 (Finset.Icc (T^4+1) (2*T^4)) j).re := by
  classical
  unfold weight weyl box
  rw [←Complex.re_sum]
  congr 1
  simp only [Finset.sum_product,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro z hz
  simp only [←AddChar.map_add_eq_mul,phase,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
  congr 1
  ring

private def Major (T : ℕ) (j : ZMod (modulus T)) : Prop :=
  ∃ q ∈ Finset.Icc 1 T, ∃ a ∈ Finset.Icc 0 q, a.Coprime q ∧
    |(q:ℤ)*j.val-(a:ℤ)*modulus T|≤T

private noncomputable def majorSum (T : ℕ) : ℝ := by
  classical
  exact (∑ j : ZMod (modulus T) with Major T j, weight T j) / modulus T

private noncomputable def minorSum (T : ℕ) : ℝ := by
  classical
  exact (∑ j : ZMod (modulus T) with ¬Major T j, weight T j) / modulus T

private theorem eq_of_phase_zero {T : ℕ} (hT : 0<T) {u : ℕ × ℕ × ℕ}
    (hu : u∈box T) (hp : phase T u=0) :
    u.1^3=u.2.1^4+u.2.2^2+1 := by
  obtain ⟨⟨_,hx⟩,⟨_,hy⟩,_,hz⟩ := (by simpa [box] using hu :
    (T^4+1≤u.1 ∧ u.1≤2*T^4) ∧ (1≤u.2.1 ∧ u.2.1≤T^3) ∧ 1≤u.2.2 ∧ u.2.2≤3*T^6)
  have h1 : u.1^3≤8*T^12 := calc
    _ ≤ (2*T^4)^3 := Nat.pow_le_pow_left hx _
    _ = _ := by ring
  have h2 : u.2.1^4≤T^12 := calc
    _ ≤ (T^3)^4 := Nat.pow_le_pow_left hy _
    _ = _ := by ring
  have h3 : u.2.2^2≤9*T^12 := calc
    _ ≤ (3*T^6)^2 := Nat.pow_le_pow_left hz _
    _ = _ := by ring
  have hpos : 0<T^12 := pow_pos hT _
  have hxlt : u.1^3 < modulus T := by unfold modulus; omega
  have hylt : u.2.1^4+u.2.2^2+1 < modulus T := by unfold modulus; omega
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).1 (sub_eq_zero.mp hp)
  simpa [Nat.ModEq,Nat.mod_eq_of_lt hxlt,Nat.mod_eq_of_lt hylt] using he

private theorem positive_total_finds_point {T : ℕ} (hT : 0<T)
    (ht : 0 < majorSum T+minorSum T) : ∃ u∈box T, u.1^3=u.2.1^4+u.2.2^2+1 := by
  classical
  by_contra! h
  have hzero (u) (hu : u∈box T) : phase T u≠0 := fun h0 => h u hu (eq_of_phase_zero hT hu h0)
  have ht0 : (∑ j : ZMod (modulus T), weight T j)=0 := by
    unfold weight
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro u hu
    rw [←Complex.re_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),if_neg (hzero u hu)]
    simp
  have split : majorSum T+minorSum T=0 := by
    unfold majorSum minorSum
    rw [←add_div,Finset.sum_filter_add_sum_filter_not,ht0,zero_div]
  linarith

/-- A positive main term from rational major arcs in the anisotropic height boxes. -/
def H1 : Prop := ∃ c : ℝ, 0<c ∧ ∃ T₀ : ℕ, ∀ T ≥ T₀, c*T ≤ majorSum T

/-- Along arbitrarily large heights the remaining frequencies have no negative
contribution of fixed positive linear order. -/
def H2 : Prop := ∀ ε : ℝ, 0<ε → ∀ B : ℕ, ∃ T ≥ B, -(ε*T) ≤ minorSum T

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266215.main := by
  rintro ⟨c,hc,T₀,hmajor⟩ hminor
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨T,hT,hm⟩ := hminor (c/2) (by linarith) (max T₀ (B+1))
  have hbig := (le_max_left T₀ (B+1)).trans hT
  have hlarge := (le_max_right T₀ (B+1)).trans hT
  have hTpos : 0<T := by omega
  have hTp : (0:ℝ)<T := by exact_mod_cast hTpos
  have htotal : 0 < majorSum T+minorSum T := by nlinarith [hmajor T hbig,mul_pos hc hTp]
  obtain ⟨⟨x,y,z⟩,hu,he⟩ := positive_total_finds_point hTpos htotal
  simp [box] at hu
  have hpow : T≤T^4 := by simpa using Nat.pow_le_pow_right (by omega : 0<T) (by decide : 1≤4)
  exact ⟨x,⟨by omega,y,z,by omega,by omega,he⟩,by omega⟩

end OMA.R_oeis_a266215_R1
