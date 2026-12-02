import ShuffleRatioEnvelope
namespace OMA.ShuffleSeparationRate
open OMA.S_oeis_a384728 OMA.ShuffleUpper
def blockCount : ℕ := 16275973349487671346503237337487307196735643973101307481571288815718700559124351562307714793333899414406751735380735676365467709792376680954654107356330118952716592
theorem block49_arithmetic (n:ℕ) (hn:27000≤n) :
    2^((n-27000)/49)*1023^((n+13)/14)<blockCount^(n/738) := by
  let k:=n/738
  let z:=(n-27000)/49
  let u:=(n+13)/14
  have hz:49*z+26251≤738*k := by dsimp [k,z];omega
  have hu:49*u≤2583*k+2625 := by dsimp [k,u];omega
  have B:(2:ℕ)^738*1023^2583≤blockCount^49 := by decide +kernel
  have D:(1023:ℕ)^2625<2^26251 := by decide +kernel
  have h:(2^z*1023^u)^49<(blockCount^k)^49 := by
    calc (2^z*1023^u)^49=2^(49*z)*1023^(49*u) := by simp only [mul_pow,←pow_mul];rw [Nat.mul_comm z 49,Nat.mul_comm u 49]
         _ ≤ 2^(49*z)*1023^(2583*k+2625) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hu)
         _ = (2^(49*z)*1023^2625)*1023^(2583*k) := by rw [pow_add,Nat.mul_comm (1023^(2583*k)) (1023^2625),←Nat.mul_assoc]
         _ < (2^(49*z)*2^26251)*1023^(2583*k) := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left D (by positivity)) (by positivity)
         _ ≤ 2^(738*k)*1023^(2583*k) := by rw [←pow_add];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hz)
         _ = (2^738*1023^2583)^k := by simp only [mul_pow,←pow_mul]
         _ ≤ (blockCount^49)^k := Nat.pow_le_pow_left B _
         _ = (blockCount^k)^49 := by simp only [←pow_mul];rw [Nat.mul_comm 49 k]
  by_contra fail
  exact (Nat.not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_gt fail) 49)) h

theorem block49_given_count (w:Fin (2*738)→Fin 2) (hw:blockCount≤numRoots w) (n:ℕ) (hn:16≤n) :
    ∃y:Fin (2*n)→Fin 2, 2^((n-27000)/49)*a n<numRoots y := by
  by_cases large:27000≤n
  · obtain ⟨y,hy⟩:=ShuffleBlocks.block_bound (block:=738) (by decide) w n
    have cap:=upper_all_14 (certificate_estimate _ 10000 1023 (by decide) OMA.ShuffleWhole.compactUpper) n
    exact ⟨y,((Nat.mul_le_mul_left _ cap).trans_lt (block49_arithmetic n large)).trans_le ((Nat.pow_le_pow_left hw _).trans hy)⟩
  · simpa only [show n-27000=0 by omega,Nat.zero_div,pow_zero,one_mul] using OMA.ShuffleTight.eventual16 n hn
end OMA.ShuffleSeparationRate
#print axioms OMA.ShuffleSeparationRate.block49_given_count
