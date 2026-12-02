import ShuffleRatioEnvelope
namespace OMA.ShuffleLongBlock
open OMA.S_oeis_a384728 OMA.ShuffleUpper
def blockCount : ℕ := 3965551704187024165793954245061007104092973392516307590428482829977904604110845038162872258067708968132330641571906179004902809092680473236395890926576262519930904704318014023796599421480300695208968829044673078521470657982156756542262058750753029294390614567411511092937668016782485209673960785421636082219163789346496860230895125079378987815187871118483505271011383245135536566791173961173501050142854505708923872590279863011199767180660330971222340364753763595725733527950241889963842120521827054589648303064521342884012502621893982194554646504126782185525436650850948350529486677677930122564646360846279260537488241831726956649429510262392487007789245210044911957004042912680678490266334482813075162965831637993036970738792912599355313920227545892963467740824729945571765616758909780877526631010631903722578119634040397311045560813758403203182215188134627075890078604746207101508894260791407098802361808697820376868566212842510127635199189087305701779524142057455282250559799922518388798
theorem block35_arithmetic (n:ℕ) (hn:116000≤n) :
    2^((n-116000)/35)*1023^((n+13)/14)<blockCount^(n/4428) := by
  let k:=n/4428
  let z:=(n-116000)/35
  let u:=(n+13)/14
  have hz:35*z+111001≤4428*k := by dsimp [k,z];omega
  have hu:35*u≤11070*k+11100 := by dsimp [k,u];omega
  have B:(2:ℕ)^4428*1023^11070≤blockCount^35 := by decide +kernel
  have D:(1023:ℕ)^11100<2^111001 := by decide +kernel
  have h:(2^z*1023^u)^35<(blockCount^k)^35 := by
    calc (2^z*1023^u)^35=2^(35*z)*1023^(35*u) := by simp only [mul_pow,←pow_mul];rw [Nat.mul_comm z 35,Nat.mul_comm u 35]
         _ ≤ 2^(35*z)*1023^(11070*k+11100) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hu)
         _ = (2^(35*z)*1023^11100)*1023^(11070*k) := by rw [pow_add,Nat.mul_comm (1023^(11070*k)) (1023^11100),←Nat.mul_assoc]
         _ < (2^(35*z)*2^111001)*1023^(11070*k) := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left D (by positivity)) (by positivity)
         _ ≤ 2^(4428*k)*1023^(11070*k) := by rw [←pow_add];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hz)
         _ = (2^4428*1023^11070)^k := by simp only [mul_pow,←pow_mul]
         _ ≤ (blockCount^35)^k := Nat.pow_le_pow_left B _
         _ = (blockCount^k)^35 := by simp only [←pow_mul];rw [Nat.mul_comm 35 k]
  by_contra fail
  exact (Nat.not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_gt fail) 35)) h

theorem block35_given_count (w:Fin (2*4428)→Fin 2) (hw:blockCount≤numRoots w) (n:ℕ) (hn:16≤n) :
    ∃y:Fin (2*n)→Fin 2, 2^((n-116000)/35)*a n<numRoots y := by
  by_cases large:116000≤n
  · obtain ⟨y,hy⟩:=ShuffleBlocks.block_bound (block:=4428) (by decide) w n
    have cap:=upper_all_14 (certificate_estimate _ 10000 1023 (by decide) OMA.ShuffleWhole.compactUpper) n
    exact ⟨y,((Nat.mul_le_mul_left _ cap).trans_lt (block35_arithmetic n large)).trans_le ((Nat.pow_le_pow_left hw _).trans hy)⟩
  · simpa only [show n-116000=0 by omega,Nat.zero_div,pow_zero,one_mul] using OMA.ShuffleTight.eventual16 n hn
end OMA.ShuffleLongBlock
#print axioms OMA.ShuffleLongBlock.block35_given_count
