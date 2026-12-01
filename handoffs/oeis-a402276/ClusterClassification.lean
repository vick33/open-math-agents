
import ClusterShape019
import ClusterTheorems
namespace Cluster10
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 600000

theorem shape_count : shapes.length = 6 ∧ shapes.Nodup := by decide +kernel

theorem shape_data : ∀ s ∈ shapes, s.length=75 ∧ s.Nodup ∧
    s.IsChain (fun x y => x < y ∧ y ≤ x+10) ∧ s.head?=some 0 ∧ s.getLast?=some 450 := by
  decide +kernel

theorem small_shape_admissibility : ∀ s ∈ shapes, ∀ q : Fin 76, q.val.Prime →
    ∃ r : Fin q.val, ∀ x ∈ s, x % q.val ≠ r.val := by decide +kernel

theorem shapes_admissible {s : List ℕ} (hs : s ∈ shapes) (p : ℕ) (hp : p.Prime) :
    ∃ r < p, ∀ x ∈ s, x % p ≠ r := by
  by_cases h : p ≤ 75
  · obtain ⟨r, hr⟩ := small_shape_admissibility s hs ⟨p, by omega⟩ hp
    exact ⟨r.val, r.isLt, hr⟩
  · classical
    by_contra! hr
    have sub : Finset.range p ⊆ s.toFinset.image (· % p) := by
      intro r hr0
      obtain ⟨x, hx, hrx⟩ := hr r (Finset.mem_range.mp hr0)
      exact Finset.mem_image.mpr ⟨x, by simpa using hx, hrx⟩
    have sz := (Finset.card_le_card sub).trans
      ((Finset.card_image_le).trans (List.toFinset_card_le s))
    simp [(shape_data s hs).1] at sz
    omega

theorem shape_classification {f : ℕ → ℕ} (h0 : f 0 = 0) (hf : StrictMono f)
    (hg : ∀ i, i+1 < 75 → f (i+1) ≤ f i + 10)
    (ha : ∀ p ∈ trialPrimes, ∃ r < p, ∀ i < 75, f i % p ≠ r) :
    ∃ s ∈ shapes, (Finset.range 75).image f = s.toFinset := by
  classical
  have tight : ∀ i < 75, f i ≤ 10*i := by
    intro i hi
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      have := ih (by omega)
      have := hg i hi
      omega
  have hu : BoundedBy f 75 (List.range 741) := by
    intro i hi
    apply List.mem_range.mpr
    have := tight i hi
    omega
  have ex : ∃ s ∈ shapes, BoundedBy f 75 s := by
    by_contra! hn
    have h := classify_sound (List.pairwise_lt_range.imp Nat.le_of_lt) (by decide : 0 < 75) h0 hf hg hu ha hn
    have h' : classify 75 (List.range 741) trialPrimes = true := class75_check
    simp [h'] at h
  obtain ⟨s, hs, cover⟩ := ex
  refine ⟨s, hs, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    simpa using cover j (Finset.mem_range.mp hj)
  · rw [Finset.card_image_of_injective _ hf.injective, Finset.card_range]
    exact (List.toFinset_card_le s).trans_eq (shape_data s hs).1


theorem actual_prime_shapes {n : ℕ} (hn : 37 < Nat.nth Nat.Prime n)
    (hg : ∀ j < 74, Nat.nth Nat.Prime (n+j+1) ≤ Nat.nth Nat.Prime (n+j)+10) :
    ∃ s ∈ shapes, (Finset.range 75).image (fun j => Nat.nth Nat.Prime (n+j) - Nat.nth Nat.Prime n) = s.toFinset := by
  let a := Nat.nth Nat.Prime n
  let f (i : ℕ) := Nat.nth Nat.Prime (n+i)-a
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have lower (i : ℕ) : a ≤ Nat.nth Nat.Prime (n+i) := inc.monotone (by omega)
  apply shape_classification (f := f) (by simp [f,a])
  · intro i j hij
    have h : Nat.nth Nat.Prime (n+i) < Nat.nth Nat.Prime (n+j) := inc (show n+i<n+j by omega)
    have := lower i
    dsimp [f]
    omega
  · intro i hi
    have h : Nat.nth Nat.Prime (n+(i+1)) ≤ Nat.nth Nat.Prime (n+i) + 10 := by
      simpa [Nat.add_assoc] using hg i (by omega)
    have := lower i
    dsimp [f]
    omega
  · intro p hp
    have hppair : p.Prime ∧ p ≤ 37 := by
      have hh : ∀ q ∈ trialPrimes, q.Prime ∧ q ≤ 37 := by decide
      exact hh p hp
    have hpos := hppair.1.pos
    let r := (p-a%p)%p
    refine ⟨r,Nat.mod_lt _ hpos,?_⟩
    intro i hi heq
    have he : a + f i = Nat.nth Nat.Prime (n+i) := by
      have := lower i
      dsimp [f]
      omega
    have hdiv : p ∣ Nat.nth Nat.Prime (n+i) := by
      rw [← he, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, heq]
      dsimp [r]
      rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.mod_lt _ hpos).le, Nat.mod_self]
    have hprime := Nat.prime_nth_prime (n+i)
    have hh := (Nat.dvd_prime hprime).mp hdiv
    have := lower i
    change 37 < a at hn
    rcases hh with hh | hh
    · exact hppair.1.ne_one hh
    · omega


end Cluster10
#print axioms Cluster10.prime_not_76
#print axioms Cluster10.shape_classification
#print axioms Cluster10.shapes_admissible
#print axioms Cluster10.shape_count
#print axioms Cluster10.actual_prime_shapes
