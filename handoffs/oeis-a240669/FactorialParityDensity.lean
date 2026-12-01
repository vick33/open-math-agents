import Mathlib

namespace FactorialParityDensity

open Finset Filter
open scoped Topology

/-- Four neighboring Thue–Morse correlation pairs lose a fixed proportion of
their total absolute weight under subdivision. -/
theorem four_pairs {g : ℕ → ℝ} (he : ∀ n, g (2*n) = g n)
    (ho : ∀ n, g (2*n+1) = -(g n+g (n+1))/2) (n : ℕ) :
    (|g (4*n)|+|g (4*n+1)|) + (|g (4*n+1)|+|g (4*n+2)|) +
    (|g (4*n+2)|+|g (4*n+3)|) + (|g (4*n+3)|+|g (4*n+4)|) ≤
    3*(|g n|+|g (n+1)|) := by
  have a : g (4*n) = g n := by rw [show 4*n=2*(2*n) by omega,he,he]
  have b : g (4*n+1) = (g (n+1)-g n)/4 := by
    rw [show 4*n+1=2*(2*n)+1 by omega,ho,he,ho]; ring
  have c : g (4*n+2) = -(g n+g (n+1))/2 := by
    rw [show 4*n+2=2*(2*n+1) by omega,he,ho]
  have d : g (4*n+3) = (g n-g (n+1))/4 := by
    rw [show 4*n+3=2*(2*n+1)+1 by omega,ho,ho,show 2*n+1+1=2*(n+1) by omega,he]; ring
  have e : g (4*n+4) = g (n+1) := by rw [show 4*n+4=2*(2*(n+1)) by omega,he,he]
  rw [a,b,c,d,e]
  rw [abs_div,abs_div,abs_div,abs_neg]
  norm_num only [abs_of_pos (by norm_num : 0 < (4:ℝ)),abs_of_pos (by norm_num : 0 < (2:ℝ))]
  linarith [abs_sub (g n) (g (n+1)),abs_sub (g (n+1)) (g n),abs_add_le (g n) (g (n+1))]

theorem correlation_mass {g : ℕ → ℝ} (he : ∀ n, g (2*n) = g n)
    (ho : ∀ n, g (2*n+1) = -(g n+g (n+1))/2) (r : ℕ) :
    ∑ n ∈ range (4^r), (|g n|+|g (n+1)|) ≤ 3^r*(|g 0|+|g 1|) := by
  have step (N : ℕ) : ∑ n ∈ range (4*N), (|g n|+|g (n+1)|) ≤
      3 * ∑ n ∈ range N, (|g n|+|g (n+1)|) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 4*(N+1)=4*N+1+1+1+1 by omega]
      simp only [sum_range_succ]
      linarith [four_pairs he ho N]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ 4,pow_succ 3,Nat.mul_comm]
    have := step (4^r)
    linarith

/-- A nondecreasing sample path advancing at least once every p steps has
at most p visits to each level. -/
theorem fiber_bound {D : ℕ → ℕ} (hm : Monotone D) {p : ℕ}
    (hs : ∀ h, D h < D (h+p)) (H t : ℕ) :
    ((range H).filter (fun h => D h=t)).card ≤ p := by
  let S := (range H).filter (fun h => D h=t)
  by_cases hn : S.Nonempty
  · let m := S.min' hn
    have hmin : m ∈ S := S.min'_mem hn
    have hsub : S ⊆ Ico m (m+p) := by
      intro h hh
      refine mem_Ico.mpr ⟨S.min'_le h hh,?_⟩
      by_contra! hle
      have ha := hm hle
      have h1 := (mem_filter.mp hmin).2
      have h2 := (mem_filter.mp hh).2
      have h3 := hs m
      omega
    exact (card_le_card hsub).trans (by simp)
  · change S.card ≤ p
    simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem sampled_mass (g : ℕ → ℝ) (D : ℕ → ℕ) (H T p : ℕ)
    (hbound : ∀ v, ((range H).filter (fun h => D h=v)).card ≤ p)
    (hend : ∀ h < H, D h < T) :
    ∑ h ∈ range H, |g (D h)| ≤ (p:ℝ) * ∑ t ∈ range T, |g t| := by
  classical
  have he := Finset.sum_fiberwise_eq_sum_filter (range H) (range T) D (fun h => |g (D h)|)
  have hc : (range H).filter (fun h => D h ∈ range T) = range H :=
    filter_eq_self.mpr fun h hh => mem_range.mpr (hend h (mem_range.mp hh))
  rw [hc] at he
  rw [←he,mul_sum]
  apply sum_le_sum
  intro t ht
  calc
    _ = ∑ h ∈ (range H).filter (fun h => D h=t), |g t| := by
      apply sum_congr rfl
      intro h hh
      rw [(mem_filter.mp hh).2]
    _ = (((range H).filter (fun h => D h=t)).card : ℝ) * |g t| := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hbound t) (abs_nonneg _)

end FactorialParityDensity