import FormalConjectures.ErdosProblems.«943»

-- Reduction Erdos943.erdos_943.R2
-- Credit: @vick33
namespace OMA.R_Erdos943_erdos_943_R2

open Nat AdditiveCombinatorics Filter Finset.HasAntidiagonal
open scoped Classical

/-- Uniformly bound the primitive pairs at each divisor. A prime dividing the
    modulus can occur just once in a coordinate after division by the gcd. -/
def H1 : Prop :=
  ∃ e : ℕ → ℝ, e =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop, ∀ g ∈ n.divisors,
    (((antidiagonal (n / g)).filter (fun z : ℕ × ℕ => z.1.Coprime z.2 ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ g → p ∣ z.1 → p ^ 2 ∣ z.1) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ g → p ∣ z.2 → p ^ 2 ∣ z.2))).card : ℝ) ≤
      (n : ℝ) ^ e n

/-- The classical subpolynomial divisor bound. -/
def H2 : Prop :=
  ∃ d : ℕ → ℝ, d =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
    (n.divisors.card : ℝ) ≤ (n : ℝ) ^ d n

theorem square_divides {a p : ℕ} (h : Powerful a) (hp : p.Prime) (hd : p ∣ a) :
    p ^ 2 ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  · exact h p (Nat.mem_primeFactors.mpr ⟨hp, hd, ha⟩)

theorem primitive_guard {g u : ℕ} (h : Powerful (g * u)) :
    ∀ p : ℕ, p.Prime → ¬ p ∣ g → p ∣ u → p ^ 2 ∣ u := by
  intro p hp hg hu
  have cop : Nat.Coprime (p ^ 2) g := ((hp.coprime_iff_not_dvd).mpr hg).pow_left 2
  exact cop.dvd_of_dvd_mul_left (square_divides h hp (dvd_mul_of_dvd_right hu g))

theorem main : H1 → H2 → type_of% @Erdos943.erdos_943 := by
  classical
  rintro ⟨e, he, hprim⟩ ⟨d, hd, hdiv⟩
  refine ⟨d + e, hd.add he, ?_⟩
  filter_upwards [hprim, hdiv, eventually_ge_atTop (1 : ℕ)] with n P D hn
  let C := fun (g : ℕ) => (antidiagonal (n / g)).filter (fun z : ℕ × ℕ => z.1.Coprime z.2 ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ g → p ∣ z.1 → p ^ 2 ∣ z.1) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ g → p ∣ z.2 → p ^ 2 ∣ z.2))
  let lifts := fun (g : ℕ) => (C g).image (fun z => (g * z.1, g * z.2))
  have count : sumRep {v : ℕ | Powerful v} n ≤ ∑ g ∈ n.divisors, (C g).card := by
    let A : Set ℕ := {v | Powerful v}
    have hpA : ∀ a ∈ A, Powerful a := fun _ h => h
    change sumRep A n ≤ _
    clear_value A
    rw [sumRep_def A n]
    refine le_trans (Finset.card_le_card (t := n.divisors.biUnion lifts) ?_) ?_
    · intro z hz
      obtain ⟨a,b⟩ := z
      obtain ⟨hs, ha, hb⟩ := Finset.mem_filter.mp hz
      have hsum : a + b = n := mem_antidiagonal.mp hs
      let g := a.gcd b
      let u := a / g
      let v := b / g
      have pos : 0 < g := by
        by_cases ap : 0 < a
        · exact Nat.gcd_pos_of_pos_left b ap
        · have az : a = 0 := by omega
          simp [g, az] at *
          omega
      have au : g * u = a := Nat.mul_div_cancel_left' (Nat.gcd_dvd_left _ _)
      have bv : g * v = b := Nat.mul_div_cancel_left' (Nat.gcd_dvd_right _ _)
      have gn : g * (u + v) = n := by rw [Nat.mul_add, au, bv, hsum]
      apply Finset.mem_biUnion.mpr
      refine ⟨g, Nat.mem_divisors.mpr ⟨⟨u+v,gn.symm⟩,by omega⟩, ?_⟩
      apply Finset.mem_image.mpr
      refine ⟨(u,v), Finset.mem_filter.mpr ⟨mem_antidiagonal.mpr ?_, ?_⟩, Prod.ext au bv⟩
      · change u + v = n / g
        rw [← gn, Nat.mul_div_cancel_left _ pos]
      · exact ⟨Nat.coprime_div_gcd_div_gcd pos, primitive_guard (au ▸ hpA _ ha), primitive_guard (bv ▸ hpA _ hb)⟩
    · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun g _ => Finset.card_image_le))
  have liftCount : (sumRep {v : ℕ | Powerful v} n : ℝ) ≤ ∑ g ∈ n.divisors, ((C g).card : ℝ) := by
    exact_mod_cast count
  calc
    (sumRep {v : ℕ | Powerful v} n : ℝ) ≤ ∑ g ∈ n.divisors, ((C g).card : ℝ) := liftCount
    _ ≤ ∑ _g ∈ n.divisors, (n : ℝ) ^ e n := Finset.sum_le_sum (fun g hg => P g hg)
    _ = (n.divisors.card : ℝ) * (n : ℝ) ^ e n := by simp
    _ ≤ (n : ℝ) ^ d n * (n : ℝ) ^ e n := mul_le_mul_of_nonneg_right D (by positivity)
    _ = (n : ℝ) ^ ((d + e) n) := by rw [Pi.add_apply, Real.rpow_add (by positivity : 0 < (n : ℝ))]

end OMA.R_Erdos943_erdos_943_R2