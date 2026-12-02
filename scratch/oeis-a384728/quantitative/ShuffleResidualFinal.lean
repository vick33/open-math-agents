import ShuffleResidualCompare
import HorizonK19H64Final
namespace OMA.ShuffleHorizon.HK19H64
open OMA.S_oeis_a384728 OMA.ShuffleFIFOLower OMA.ShuffleFIFOLower.Table
open OMA.ShuffleRedirect OMA.ShuffleRedirect.CertK19
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem window (t : ℕ) : 59098996000*1660000^t*1903≤103*1000000^t*
    (numRoots (alternating (n:=64+t))+numRoots (alternating (n:=64+1+t))) := by
  change 59098996000*1660000^t*weight table 0 ≤ _
  apply table_window table 19 349525 174762 1660000 1000000 16383 28 64 59098996000 103 0 _ _ all_rows _ t
  · unfold PhaseCorrect
    decide
  · rfl
  · exact temporal_sound _ _ raw _ _ _ _ _ rows

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem residual658 (n : ℕ) (hn:658≤n) :
    ∃ y : Fin (2*n)→Fin 2, a n < numRoots y := by
  apply residual_eventual (fun r=>2^r) 1660000 1000000 1903 64 59098996000 103 658
    (by decide) (by decide) _ window _ hn
  · intro j
    fin_cases j <;> unfold ResidualGood <;> decide +kernel
  · exact OMA.ShuffleUpper.residual_upper
      (OMA.ShuffleUpper.certificate_estimate _ 10000 1023 (by decide) OMA.ShuffleWhole.compactUpper)
end OMA.ShuffleHorizon.HK19H64
#print axioms OMA.ShuffleHorizon.HK19H64.residual658
