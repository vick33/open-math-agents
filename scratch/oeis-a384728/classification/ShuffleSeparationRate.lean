import TightFinal
namespace OMA.ShuffleSeparationRate
open OMA.S_oeis_a384728 OMA.ShuffleFIFOLower OMA.ShuffleHorizon OMA.ShuffleHorizon.HK19H64 OMA.ShuffleGapTable
theorem windowReduced (t:ℕ) : 59098996000*1903*83^t≤103*50^t*
    (numRoots (alternating (n:=64+t))+numRoots (alternating (n:=65+t))) := by
  have H:=window t
  rw [show (1660000:ℕ)=20000*83 by decide,show (1000000:ℕ)=20000*50 by decide,mul_pow,mul_pow] at H
  have aux:20000^t*(59098996000*1903*83^t)≤20000^t*(103*50^t*
      (numRoots (alternating (n:=64+t))+numRoots (alternating (n:=65+t)))) := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H
  exact Nat.le_of_mul_le_mul_left aux (by positivity)
def factor (n:ℕ) := 2^((n-153)/59)
def Good (n:ℕ) := 103*50^(n-65)*(factor n*upperAt n)<59098996000*1903*83^(n-65)
instance (n:ℕ) : Decidable (Good n) := by unfold Good;infer_instance
theorem upper_period (n:ℕ) (hn:154≤n) : upperAt (n+826)=1023^59*upperAt n := by
  have eq:residue (n+826)=residue n:=Fin.ext (by change (n+826)%14=n%14;omega)
  have ha:¬n/14≤10:=by omega
  have hb:¬(n+826)/14≤10:=by omega
  simp only [upperAt,if_neg ha,if_neg hb,eq]
  rw [show (n+826)/14-10=59+(n/14-10) by omega,pow_add,Nat.mul_assoc]
theorem next (n:ℕ) (hn:154≤n) (h:Good n) : Good (n+826) := by
  have step:(50:ℕ)^826*(2^14*1023^59)≤83^826 := by decide +kernel
  unfold Good at h ⊢
  rw [upper_period n hn,show n+826-65=(n-65)+826 by omega,pow_add,pow_add]
  have factorEq:factor (n+826)=2^14*factor n := by unfold factor;rw [show (n+826-153)/59=14+(n-153)/59 by omega,pow_add]
  rw [factorEq]
  have hp:0<50^826*(2^14*1023^59):=by positivity
  have H:=(Nat.mul_lt_mul_of_pos_right h hp).trans_le (Nat.mul_le_mul_left _ step)
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem base : (List.range 826).all (fun i=>decide (Good (154+i)))=true := by decide +kernel
theorem every (n:ℕ) (hn:154≤n) : Good n := by
  let r:=(n-154)%826
  have hr:r<826:=Nat.mod_lt _ (by decide)
  have chain (k:ℕ):Good (154+r+826*k) := by
    induction k with
    | zero=> simpa using of_decide_eq_true (List.all_eq_true.mp base r (List.mem_range.mpr hr))
    | succ k ih=>
      rw [show 154+r+826*(k+1)=154+r+826*k+826 by ring];exact next _ (by omega) ih
  have H:=chain ((n-154)/826)
  rwa [show 154+r+826*((n-154)/826)=n by dsimp [r];omega] at H

theorem winning_multiple (n:ℕ) (hn:154≤n) :
    ∃y:Fin (2*n)→Fin 2, factor n*a n<numRoots y := by
  let t:=n-65
  have window:=windowReduced t
  have good:=every n hn
  change 103*50^t*(factor n*upperAt n)<59098996000*1903*83^t at good
  obtain ⟨x,hx⟩:=OMA.ShuffleThreshold.pad (by dsimp [t];omega : 0<64+t) (by dsimp [t];omega : 64+t≤n) (alternating (n:=64+t))
  obtain ⟨y,hy⟩:=OMA.ShuffleThreshold.pad (by dsimp [t];omega : 0<65+t) (by dsimp [t];omega : 65+t≤n) (alternating (n:=65+t))
  have small := Nat.mul_le_mul_left (103*50^t) (Nat.mul_le_mul_left (factor n) (upper initialAll n))
  have combined:= (small.trans_lt good).trans_le window
  by_cases odd:(64+t)%2=1
  · rw [odd_zero _ odd,Nat.zero_add] at combined
    exact ⟨y,(Nat.lt_of_mul_lt_mul_left combined).trans_le hy⟩
  · rw [odd_zero (65+t) (by omega),Nat.add_zero] at combined
    exact ⟨x,(Nat.lt_of_mul_lt_mul_left combined).trans_le hx⟩
theorem exponential_separation (n:ℕ) (hn:16≤n) :
    ∃y:Fin (2*n)→Fin 2, 2^((n-153)/59)*a n<numRoots y := by
  by_cases large:154≤n
  · exact winning_multiple n large
  · simpa only [show n-153=0 by omega,Nat.zero_div,pow_zero,one_mul] using OMA.ShuffleTight.eventual16 n hn
end OMA.ShuffleSeparationRate
#print axioms OMA.ShuffleSeparationRate.exponential_separation
#print axioms OMA.ShuffleSeparationRate.winning_multiple
