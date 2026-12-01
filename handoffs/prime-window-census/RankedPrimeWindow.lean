import Mathlib.NumberTheory.PrimeCounting

namespace OMA.RankedPrimeWindow

private theorem count_window {a b : ℕ} (hab : a ≤ b) :
    Nat.count Nat.Prime (b+1) =
      Nat.count Nat.Prime a + ((Finset.Icc a b).filter Nat.Prime).card := by
  let L := (Finset.range a).filter Nat.Prime
  let R := (Finset.Icc a b).filter Nat.Prime
  have split : (Finset.range (b+1)).filter Nat.Prime = L ∪ R := by
    ext x
    simp only [L,R,Finset.mem_filter,Finset.mem_union,Finset.mem_range,Finset.mem_Icc]
    constructor
    · rintro ⟨hx,hp⟩
      rcases lt_or_ge x a with h|h
      · exact Or.inl ⟨h,hp⟩
      · exact Or.inr ⟨⟨h,by omega⟩,hp⟩
    · rintro (⟨hx,hp⟩|⟨⟨_,hx⟩,hp⟩) <;> exact ⟨by omega,hp⟩
  have disjoint : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro x hL hR
    simp only [L,R,Finset.mem_filter,Finset.mem_range,Finset.mem_Icc] at hL hR
    omega
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range,split,
    Finset.card_union_of_disjoint disjoint]

/-- At least `m+1` primes in the closed interval produce a consecutive block
of that many ranked primes, starting at rank `count Prime a + 1`. -/
theorem consecutive_primes_of_card {a b m : ℕ}
    (h : m+1 ≤ ((Finset.Icc a b).filter Nat.Prime).card) :
    ∃ n : ℕ, 0<n ∧ (∀ i≤m, a≤Nat.nth Nat.Prime (n+i-1) ∧ Nat.nth Nat.Prime (n+i-1)≤b) ∧
      ∀ L, Nat.nth Nat.Prime L<a → L<n := by
  have hab : a ≤ b := by
    by_contra! hbad
    have empty : Finset.Icc a b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have := Finset.mem_Icc.mp hx
      omega
    simp [empty] at h
  have counted := count_window hab
  refine ⟨Nat.count Nat.Prime a+1,by omega,?_,?_⟩
  · intro i hi
    have leIndex : Nat.count Nat.Prime a ≤ (Nat.count Nat.Prime a+1)+i-1 := by omega
    have ltIndex : (Nat.count Nat.Prime a+1)+i-1 < Nat.count Nat.Prime (b+1) := by omega
    exact ⟨(Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp leIndex,
      Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count ltIndex)⟩
  · intro L hL
    have : L < Nat.count Nat.Prime a := by
      by_contra! hge
      exact (not_le_of_gt hL) ((Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp hge)
    omega

end OMA.RankedPrimeWindow

#print axioms OMA.RankedPrimeWindow.consecutive_primes_of_card
