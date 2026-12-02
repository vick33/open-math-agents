import OuterShortAll
import Outer15Theorem
import ShuffleClassificationCore
namespace OMA.ShuffleSharp
open OMA.S_oeis_a384728 OMA.ShuffleUpper OMA.ShuffleOuter OMA.ShuffleTight
theorem max_small (n:ℕ) (hn:n≤15) (w:Fin (2*n)→Bit) : numRoots w≤cap n :=
  max_small_of_pages allShort all15 n hn w
theorem maximizes_iff (n:ℕ) (pos:0<n) :
    (∀w:Fin (2*n)→Fin 2,numRoots w≤a n) ↔ n≤13 ∨ n=15 :=
  maximizes_of_bounds max_small n pos
theorem sharp_cutoff (N:ℕ) :
    (∀n:ℕ,N≤n→∃w:Fin (2*n)→Fin 2,a n<numRoots w) ↔ 16≤N :=
  sharp_of_bounds maximizes_iff N
theorem exact_small_max (n:ℕ) (pos:0<n) (hn:n≤15) :
    (∀w:Fin (2*n)→Fin 2,numRoots w≤cap n) ∧ ∃w:Fin (2*n)→Fin 2,numRoots w=cap n :=
  exact_small_of_bounds max_small n pos hn
end OMA.ShuffleSharp
#print axioms OMA.ShuffleSharp.maximizes_iff
#print axioms OMA.ShuffleSharp.sharp_cutoff
#print axioms OMA.ShuffleSharp.exact_small_max
