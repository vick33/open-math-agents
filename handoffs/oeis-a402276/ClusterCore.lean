import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Finset.Card
set_option autoImplicit false
namespace Cluster10

/-- Last point in the first component reachable from an initial bound. -/
def edge (b : ℕ) : List ℕ → ℕ
  | [] => b
  | x :: xs => if x ≤ b + 10 then edge (max b x) xs else b

theorem le_edge {b : ℕ} (u : List ℕ) : b ≤ edge b u := by
  induction u generalizing b with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [edge]; split
    · exact (le_max_left ..).trans (ih (b := max b x))
    · exact le_rfl

theorem edge_gap {u : List ℕ} (hs : u.Pairwise (· ≤ ·)) {x : ℕ}
    (hx : x ∈ u) (b : ℕ) :
    x ≤ edge b u ∨ edge b u + 10 < x := by
  induction u generalizing b with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.pairwise_cons] at hs
    rw [List.mem_cons] at hx
    simp only [edge]; split <;> rename_i h
    · rcases hx with rfl | hx
      · exact Or.inl ((le_max_right ..).trans (le_edge ys))
      · exact ih hs.2 hx _
    · apply Or.inr
      rcases hx with rfl | hx
      · omega
      · exact (Nat.lt_of_not_ge h).trans_le (hs.1 _ hx)

def initialPart (b : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x ≤ b + 10 then x :: initialPart (max b x) xs else []

theorem initialPart_sub (b : ℕ) (u : List ℕ) : (initialPart b u).Sublist u := by
  induction u generalizing b with
  | nil => exact List.Sublist.slnil
  | cons x xs ih =>
    rw [initialPart]; split
    · exact (ih _).cons_cons _
    · exact List.nil_sublist _

theorem mem_initialPart {u : List ℕ} (hs : u.Pairwise (· ≤ ·)) {v : ℕ}
    (hv : v ∈ u) (b : ℕ) (hle : v ≤ edge b u) : v ∈ initialPart b u := by
  induction u generalizing b with
  | nil => simp at hv
  | cons x xs ih =>
    rw [List.pairwise_cons] at hs
    rw [List.mem_cons] at hv
    simp only [initialPart, edge] at hle ⊢
    split <;> rename_i hh
    · rw [if_pos hh] at hle
      rcases hv with rfl | hv
      · simp
      · exact List.mem_cons_of_mem _ (ih hs.2 hv _ hle)
    · rw [if_neg hh] at hle
      rcases hv with rfl | hv
      · omega
      · have := hs.1 _ hv
        omega

def step (u : List ℕ) (p r : ℕ) : List ℕ :=
  initialPart 0 (u.filter (fun x => x % p != r))

def BoundedBy (f : ℕ → ℕ) (k : ℕ) (u : List ℕ) : Prop :=
  ∀ i < k, f i ∈ u

theorem step_covers {f : ℕ → ℕ} {u : List ℕ} {k p r : ℕ}
    (hs : u.Pairwise (· ≤ ·)) (h0 : f 0 = 0)
    (hg : ∀ i, i+1 < k → f (i+1) ≤ f i + 10)
    (hu : BoundedBy f k u) (hr : ∀ i < k, f i % p ≠ r) :
    BoundedBy f k (step u p r) := by
  let v := u.filter (fun x => x % p != r)
  have vs : v.Pairwise (· ≤ ·) := hs.filter _
  have mem : ∀ i < k, f i ∈ v := fun i hi => List.mem_filter.mpr ⟨hu i hi, by simpa using hr i hi⟩
  have bound : ∀ i < k, f i ≤ edge 0 v := by
    intro i hi
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      rcases edge_gap vs (mem (i+1) hi) 0 with h | h
      · exact h
      · have := ih (by omega)
        have := hg i hi
        omega
  exact fun i hi => mem_initialPart vs (mem i hi) 0 (bound i hi)

def test (k : ℕ) (u : List ℕ) : List ℕ → Bool
  | [] => decide (u.length < k)
  | p :: ps => if u.length < k then true else
      (List.range p).all fun r => r == 0 || test k (step u p r) ps

theorem step_sorted {u : List ℕ} (hs : u.Pairwise (· ≤ ·)) (p r : ℕ) :
    (step u p r).Pairwise (· ≤ ·) := (hs.filter _).sublist (initialPart_sub 0 _)

theorem enough_slots {u : List ℕ} {f : ℕ → ℕ} {k : ℕ}
    (hu : BoundedBy f k u) (hf : StrictMono f) : k ≤ u.length := by
  classical
  have hh : (Finset.range k).image f ⊆ u.toFinset := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    simpa using hu j (Finset.mem_range.mp hj)
  have hc := Finset.card_le_card hh
  rw [Finset.card_image_of_injective _ hf.injective, Finset.card_range] at hc
  exact hc.trans (List.toFinset_card_le _)

theorem test_sound {f : ℕ → ℕ} {k : ℕ} {u : List ℕ} {ps : List ℕ}
    (hs : u.Pairwise (· ≤ ·)) (hk : 0 < k) (h0 : f 0 = 0) (hf : StrictMono f)
    (hg : ∀ i, i+1 < k → f (i+1) ≤ f i + 10)
    (hu : BoundedBy f k u)
    (ha : ∀ p ∈ ps, ∃ r < p, ∀ i < k, f i % p ≠ r) :
    test k u ps = false := by
  induction ps generalizing u with
  | nil => simpa [test] using enough_slots hu hf
  | cons p ps ih =>
    obtain ⟨r, hr, hp⟩ := ha p (by simp)
    rw [test, if_neg (by simpa using enough_slots hu hf)]
    rw [Bool.eq_false_iff]
    intro ht
    have h := List.all_eq_true.mp ht r (List.mem_range.mpr hr)
    have hr0 : r ≠ 0 := by simpa [h0, ne_comm] using hp 0 hk
    have haveFalse := ih (step_sorted hs p r) (step_covers hs h0 hg hu hp)
      (fun q hq => ha q (by simp [hq]))
    simp [haveFalse, hr0] at h


theorem short_test {u : List ℕ} {k : ℕ} (h : u.length < k) (ps : List ℕ) :
    test k u ps = true := by cases ps <;> simp [test, h]

theorem closed_node (k : ℕ) (u : List ℕ) (p : ℕ) (ps rs : List ℕ)
    (hd : (List.range p).all (fun r => r == 0 || rs.contains r || decide ((step u p r).length < k)) = true)
    (hl : ∀ r ∈ rs, test k (step u p r) ps = true) : test k u (p :: ps) = true := by
  rw [test]
  split
  · rfl
  · apply List.all_eq_true.mpr
    intro r hr
    by_cases h0 : r = 0
    · simp [h0]
    by_cases hrs : r ∈ rs
    · simp [hl r hrs]
    have h := List.all_eq_true.mp hd r hr
    simp [h0, hrs] at h
    simp [short_test h ps]

end Cluster10