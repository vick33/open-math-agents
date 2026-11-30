import OptimistMany
namespace OptimistHalf
open OptimistWitness OptimistExtremal OptimistAbundance
open Finset

def doubles (n j v : ℤ) := j=2*v ∨ j+n=2*v

theorem two_only (n j v a b : ℤ) (hj : 0 ≤ j ∧ j < n) (hv : 0 ≤ v ∧ v < n)
    (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n) (ne : a≠b)
    (ba : position n a j=letter a v) (bb : position n b j=letter b v) : doubles n j v := by
  unfold position letter at ba bb
  unfold doubles
  split_ifs at ba bb <;> omega

def correction (a j v : ℤ) : ℤ := (if a ≤ j then 1 else 0) - 2*(if a ≤ v then 1 else 0)

theorem correction_four (a j v : ℤ) : correction a j v ∈ ({-2,-1,0,1} : Finset ℤ) := by
  unfold correction; split_ifs <;> decide

theorem doubling_inj (n j v a b : ℤ) (hj : 0 ≤ j ∧ j < n) (hv : 0 ≤ v ∧ v < n)
    (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n)
    (ca : doubles (n+1) (position n a j) (letter a v))
    (cb : doubles (n+1) (position n b j) (letter b v))
    (same : correction a j v=correction b j v) : a=b := by
  unfold doubles position letter at ca cb
  unfold correction at same
  split_ifs at ca cb same <;> omega

instance (n j v : ℤ) : Decidable (doubles n j v) := by unfold doubles; infer_instance

theorem four_candidates (n j v : ℤ) (hj : 0 ≤ j ∧ j < n) (hv : 0 ≤ v ∧ v < n) :
    ((Icc 1 n).filter fun a => doubles (n+1) (position n a j) (letter a v)).card ≤ 4 := by
  classical
  have sm : ({-2,-1,0,1} : Finset ℤ).card=4 := by decide
  rw [←sm]
  apply Finset.card_le_card_of_injOn (fun a => correction a j v)
  · intro a _; exact correction_four _ _ _
  · intro a ha b hb co
    have ax := Finset.mem_filter.mp ha
    have bx := Finset.mem_filter.mp hb
    exact doubling_inj _ _ _ _ _ hj hv (Finset.mem_Icc.mp ax.1) (Finset.mem_Icc.mp bx.1) ax.2 bx.2 co

/-- Two increasing sequences in an interval of length r have differences of diameter at most r. -/
theorem error_oscillation {m : ℕ} (e f : Fin m → ℤ) (r : ℤ) (em : Monotone e) (fm : Monotone f)
    (eb : ∀ i, 0 ≤ e i ∧ e i ≤ r) (fb : ∀ i, 0 ≤ f i ∧ f i ≤ r) (i j : Fin m) :
    (e i - f i) - (e j - f j) ≤ r := by
  rcases le_total i j with ij | ji
  · have := em ij; have := fm ij; have := eb i; have := eb j; have := fb i; have := fb j; omega
  · have := em ji; have := fm ji; have := eb i; have := eb j; have := fb i; have := fb j; omega


/-- Summing all ten possible nearby jumps costs at most ten total variations. -/
theorem jump_charge (m : ℕ) (hm : 5 ≤ m) (r : ℤ) (f : ℕ → ℤ)
    (bounds : ∀ i, 0 ≤ f i ∧ f i ≤ r) :
    ∑ i ∈ range m, (f (i+5)-f (i-5)) ≤ 10*r := by
  have above := Finset.sum_range_add f 5 m
  have below := Finset.sum_range_add (fun i => f (i-5)) 5 (m-5)
  have tail := Finset.sum_range_add f (m-5) 10
  have lo : 0 ≤ ∑ i ∈ range 5, f (i-5) := Finset.sum_nonneg fun i _ => (bounds _).1
  have lo0 : 0 ≤ ∑ i ∈ range 5, f i := Finset.sum_nonneg fun i _ => (bounds _).1
  have cap : ∑ i ∈ range 10, f (m-5+i) ≤ 10*r := by
    calc
      _ ≤ ∑ _i ∈ range 10, r := Finset.sum_le_sum fun i _ => (bounds _).2
      _ = _ := by simp
  rw [show 5+(m-5)=m by omega] at below
  simp only [Nat.add_sub_cancel_left] at below
  rw [show m-5+10=5+m by omega] at tail
  have shift : (∑ i ∈ range m, f (i+5)) = ∑ i ∈ range m, f (5+i) := by
    apply Finset.sum_congr rfl; intro i _; rw [Nat.add_comm i 5]
  rw [Finset.sum_sub_distrib,shift]
  linarith

theorem few_large_jumps (m : ℕ) (hm : 5 ≤ m) (r s : ℤ) (f : ℕ → ℤ) (q : ℕ → ℕ)
    (mono : Monotone f) (bounds : ∀ i, 0 ≤ f i ∧ f i ≤ r) :
    let bad := (range m).filter fun i => i-5 ≤ q i ∧ q i ≤ i+5 ∧ s < |f (q i)-f i|
    (bad.card:ℤ)*s ≤ 10*r := by
  classical
  intro bad
  have point (i : ℕ) (hi : i ∈ bad) : s ≤ f (i+5)-f (i-5) := by
    obtain ⟨_,h1,h2,h3⟩ := Finset.mem_filter.mp hi
    have a := mono h1
    have b := mono h2
    have c := mono (show i-5 ≤ i by omega)
    have d := mono (show i ≤ i+5 by omega)
    by_cases e : 0 ≤ f (q i)-f i
    · rw [abs_of_nonneg e] at h3; omega
    · rw [abs_of_neg (by omega : f (q i)-f i<0)] at h3; omega
  have inc : bad ⊆ range m := Finset.filter_subset _ _
  calc
    _ = ∑ _i ∈ bad, s := by simp
    _ ≤ ∑ i ∈ bad, (f (i+5)-f (i-5)) := Finset.sum_le_sum point
    _ ≤ ∑ i ∈ range m, (f (i+5)-f (i-5)) :=
      Finset.sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => sub_nonneg.mpr (mono (by omega)))
    _ ≤ _ := jump_charge m hm r f bounds

#print axioms two_only
#print axioms four_candidates
#print axioms error_oscillation
#print axioms jump_charge
#print axioms few_large_jumps
end OptimistHalf

