import ShuffleSeparationRate
namespace OMA.ShuffleSeparationRate
open OMA.S_oeis_a384728 OMA.ShuffleFIFOLower OMA.ShuffleHorizon OMA.ShuffleGapTable
theorem quantity (n:ℕ) (hn:65≤n) :
    ∃y:Fin (2*n)→Fin 2,59098996000*1903*83^(n-65)≤103*50^(n-65)*numRoots y := by
  let t:=n-65
  have H:=windowReduced t
  by_cases odd:(64+t)%2=1
  · rw [odd_zero _ odd,Nat.zero_add] at H
    obtain ⟨y,hy⟩:=OMA.ShuffleThreshold.pad (by dsimp [t];omega : 0<65+t) (by dsimp [t];omega : 65+t≤n) (alternating (n:=65+t))
    exact ⟨y,H.trans (Nat.mul_le_mul_left _ hy)⟩
  · rw [odd_zero (65+t) (by omega),Nat.add_zero] at H
    obtain ⟨y,hy⟩:=OMA.ShuffleThreshold.pad (by dsimp [t];omega : 0<64+t) (by dsimp [t];omega : 64+t≤n) (alternating (n:=64+t))
    exact ⟨y,H.trans (Nat.mul_le_mul_left _ hy)⟩
def RationalGood (n:ℕ):Prop :=
  103*50^(n-65)*(20237^(n-154)*upperAt n)<59098996000*1903*83^(n-65)*20000^(n-154)
instance (n:ℕ):Decidable (RationalGood n):=by unfold RationalGood;infer_instance
theorem rational_next (n:ℕ) (hn:154≤n) (h:RationalGood n):RationalGood (n+14) := by
  have upper14:upperAt (n+14)=1023*upperAt n:=by
    have eq:residue (n+14)=residue n:=Fin.ext (by change (n+14)%14=n%14;omega)
    simp only [upperAt,if_neg (show ¬(n+14)/14≤10 by omega),if_neg (show ¬n/14≤10 by omega),eq]
    rw [show (n+14)/14-10=1+(n/14-10) by omega,pow_add,pow_one,Nat.mul_assoc]
  have step:50^14*(20237^14*1023)≤83^14*20000^14 := by decide +kernel
  have hp:0<50^14*(20237^14*1023):=by positivity
  have H:=(Nat.mul_lt_mul_of_pos_right h hp).trans_le (Nat.mul_le_mul_left _ step)
  unfold RationalGood at H ⊢
  rw [upper14,show n+14-65=(n-65)+14 by omega,show n+14-154=(n-154)+14 by omega]
  simp only [pow_add]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H
theorem rational_all (n:ℕ) (hn:154≤n):RationalGood n:=by
  have h0:(List.range 14).all (fun i=>decide (RationalGood (154+i)))=true := by decide +kernel
  let r:=(n-154)%14
  have hr:r<14:=Nat.mod_lt _ (by decide)
  have induction_step (k:ℕ):RationalGood (154+r+14*k) := by
    induction k with
    | zero=> simpa using of_decide_eq_true (List.all_eq_true.mp h0 r (List.mem_range.mpr hr))
    | succ k ih=>rw [show 154+r+14*(k+1)=154+r+14*k+14 by ring];exact rational_next _ (by omega) ih
  have H:=induction_step ((n-154)/14)
  rwa [show 154+r+14*((n-154)/14)=n by dsimp [r];omega] at H
theorem rational_separation (n:ℕ) (hn:16≤n) :
    ∃y:Fin (2*n)→Fin 2,20237^(n-154)*a n<20000^(n-154)*numRoots y := by
  by_cases large:154≤n
  · obtain ⟨y,hy⟩:=quantity n (by omega)
    have h:=rational_all n large
    have small:=Nat.mul_le_mul_left (103*50^(n-65)) (Nat.mul_le_mul_left (20237^(n-154)) (upper initialAll n))
    have combo:=(small.trans_lt h).trans_le (Nat.mul_le_mul_right (20000^(n-154)) hy)
    refine ⟨y,Nat.lt_of_mul_lt_mul_left (a:=103*50^(n-65)) ?_⟩
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using combo
  · simpa only [show n-154=0 by omega,pow_zero,one_mul] using OMA.ShuffleTight.eventual16 n hn
end OMA.ShuffleSeparationRate
#print axioms OMA.ShuffleSeparationRate.rational_separation
