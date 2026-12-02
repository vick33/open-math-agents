import TightNorm
import Boundary49Final
import RootBatch16Final
import RootBatch17Final
import RootBatch18Final
import RootBatch19Final
import RootBatch20Final
import RootBatch21Final
import RootBatch22Final
import RootBatch23Final
import RootBatch24Final
import RootBatch25Final
import RootBatch26Final
import RootBatch27Final
import RootBatch28Final
import RootBatch29Final
namespace OMA.ShuffleTight
open OMA.S_oeis_a384728 OMA.ShuffleUpper OMA.ShuffleBoundary OMA.ShuffleParallel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem finitePage : (List.range 19).all (fun i=>decide (V (30+i) 0<nearBound (30+i)))=true := by decide +kernel
theorem eventual16 (n:ℕ) (hn:16≤n) : ∃y:Fin (2*n)→Fin 2, a n<numRoots y := by
  by_cases large:49≤n
  · exact eventual49 n large
  by_cases mid:30≤n
  · have h:=List.all_eq_true.mp finitePage (n-30) (List.mem_range.mpr (by omega))
    rw [show 30+(n-30)=n by omega] at h
    exact ⟨_,(closing_root n _ (repaired n (by omega) 0)).trans_lt
      ((of_decide_eq_true h).trans_le (nearBound_sound n (by omega) (by omega)))⟩
  interval_cases n
  · exact ⟨N16.challenger,N16.wins⟩
  · exact ⟨N17.challenger,N17.wins⟩
  · exact ⟨N18.challenger,N18.wins⟩
  · exact ⟨N19.challenger,N19.wins⟩
  · exact ⟨N20.challenger,N20.wins⟩
  · exact ⟨N21.challenger,N21.wins⟩
  · exact ⟨N22.challenger,N22.wins⟩
  · exact ⟨N23.challenger,N23.wins⟩
  · exact ⟨N24.challenger,N24.wins⟩
  · exact ⟨N25.challenger,N25.wins⟩
  · exact ⟨N26.challenger,N26.wins⟩
  · exact ⟨N27.challenger,N27.wins⟩
  · exact ⟨N28.challenger,N28.wins⟩
  · exact ⟨N29.challenger,N29.wins⟩
end OMA.ShuffleTight
#print axioms OMA.ShuffleTight.eventual16
