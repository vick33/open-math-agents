import Mathlib
namespace OMA.ReversibleTransfer
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]

/-- Reflection of every edge reverses each walk of any length. -/
theorem power_reflect (A : Matrix ι ι R) (J : ι ≃ ι)
    (edge : ∀ i j, A i j = A (J j) (J i)) (n : ℕ) (i j : ι) :
    (A^n) i j = (A^n) (J j) (J i) := by
  let f := Matrix.reindexRingEquiv R J.symm
  have ha : f A = A.transpose := by
    ext x y
    exact (edge y x).symm
  have h : f (A^n) = (A^n).transpose := by
    rw [map_pow,ha,Matrix.transpose_pow]
  exact (congrArg (fun M : Matrix ι ι R => M j i) h).symm

/-- Two forward vectors suffice for a return count whenever the origin is fixed. -/
theorem split_return (A : Matrix ι ι R) (J : ι ≃ ι) (o : ι) (fixed : J o=o)
    (edge : ∀ i j, A i j = A (J j) (J i)) (n m : ℕ) :
    (A^(n+m)) o o = ∑ s, (A^m) s o * (A^n) (J s) o := by
  rw [pow_add,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [power_reflect A J edge n o s,fixed,mul_comm]

theorem even_return (A : Matrix ι ι R) (J : ι ≃ ι) (o : ι) (fixed : J o=o)
    (edge : ∀ i j, A i j = A (J j) (J i)) (n : ℕ) :
    (A^(2*n)) o o = ∑ s, (A^n) s o * (A^n) (J s) o := by
  simpa only [two_mul] using split_return A J o fixed edge n n

theorem odd_return (A : Matrix ι ι R) (J : ι ≃ ι) (o : ι) (fixed : J o=o)
    (edge : ∀ i j, A i j = A (J j) (J i)) (n : ℕ) :
    (A^(2*n+1)) o o = ∑ s, (A^(n+1)) s o * (A^n) (J s) o := by
  simpa only [two_mul,Nat.add_assoc] using split_return A J o fixed edge n (n+1)
end OMA.ReversibleTransfer
#print axioms OMA.ReversibleTransfer.even_return
#print axioms OMA.ReversibleTransfer.odd_return

