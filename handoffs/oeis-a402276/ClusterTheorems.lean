import ClusterCert017
namespace Cluster10

def trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37]

theorem local_ceiling {f : ℕ → ℕ} (h0 : f 0 = 0) (hf : StrictMono f)
    (hg : ∀ i, i+1 < 76 → f (i+1) ≤ f i + 10)
    (ha : ∀ p ∈ trialPrimes, ∃ r < p, ∀ i < 76, f i % p ≠ r) : False := by
  have tight : ∀ i < 76, f i ≤ 10*i := by
    intro i hi
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      have := ih (by omega)
      have := hg i hi
      omega
  have hu : BoundedBy f 76 (List.range 751) := by
    intro i hi
    apply List.mem_range.mpr
    have := tight i hi
    omega
  have h := test_sound (List.pairwise_lt_range.imp Nat.le_of_lt) (by decide : 0 < 76) h0 hf hg hu ha
  have h' : test 76 (List.range 751) trialPrimes = true := no76_check
  simp [h'] at h

theorem prime_not_76 {n : ℕ} (hn : 37 < Nat.nth Nat.Prime n) :
    ¬∀ j < 75, Nat.nth Nat.Prime (n+j+1) ≤ Nat.nth Nat.Prime (n+j)+10 := by
  intro hg
  let a := Nat.nth Nat.Prime n
  let f (i : ℕ) := Nat.nth Nat.Prime (n+i)-a
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have lower (i : ℕ) : a ≤ Nat.nth Nat.Prime (n+i) := inc.monotone (by omega)
  apply local_ceiling (f := f) (by simp [f,a])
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

set_option maxRecDepth 10000
set_option maxHeartbeats 600000
def extremal : List ℕ := [0,2,6,12,14,20,24,26,30,32,42,44,54,62,72,80,86,96,102,110,116,122,132,140,144,146,150,156,164,174,182,186,194,200,206,210,212,216,224,234,242,252,254,264,266,270,272,276,284,290,296,306,312,320,326,336,342,350,354,356,366,374,380,384,392,402,410,416,420,422,426,432,440,444,450]

theorem extremal_size : extremal.length = 75 := by decide
theorem extremal_gaps : extremal.IsChain (fun x y => x < y ∧ y ≤ x+10) := by decide
theorem extremal_admissible (p : ℕ) (hp : p.Prime) :
    ∃ r < p, ∀ x ∈ extremal, x % p ≠ r := by
  by_cases h : p ≤ 75
  · have hh : ∀ q : Fin 76, q.val.Prime →
        ∃ r : Fin q.val, ∀ x ∈ extremal, x % q.val ≠ r.val := by decide
    obtain ⟨r, hr⟩ := hh ⟨p, by omega⟩ hp
    exact ⟨r.val, r.isLt, hr⟩
  · classical
    by_contra! hr
    have sub : Finset.range p ⊆ extremal.toFinset.image (· % p) := by
      intro r hr0
      obtain ⟨x, hx, hrx⟩ := hr r (Finset.mem_range.mp hr0)
      exact Finset.mem_image.mpr ⟨x, by simpa using hx, hrx⟩
    have sz := (Finset.card_le_card sub).trans
      ((Finset.card_image_le).trans (List.toFinset_card_le extremal))
    simp [extremal_size] at sz
    omega

end Cluster10
#print axioms Cluster10.prime_not_76
#print axioms Cluster10.extremal_admissible