import PrimeWindowCert
import RankedPrimeWindow
namespace OMA.WindowEleven
open OMA.PrimeWindowCert
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem certified2 : Nat.Prime 2 := by decide +kernel
theorem certified5 : Nat.Prime 5 := by decide +kernel
theorem certified7 : Nat.Prime 7 := by decide +kernel
theorem certified11 : Nat.Prime 11 := by decide +kernel
theorem certified13 : Nat.Prime 13 := by decide +kernel
theorem certified17 : Nat.Prime 17 := by decide +kernel
theorem certified19 : Nat.Prime 19 := by decide +kernel
theorem certified23 : Nat.Prime 23 := by decide +kernel
theorem certified29 : Nat.Prime 29 := by decide +kernel
theorem certified37 : Nat.Prime 37 := by decide +kernel
theorem certified41 : Nat.Prime 41 := by decide +kernel
theorem certified47 : Nat.Prime 47 := by decide +kernel
theorem certified53 : Nat.Prime 53 := by decide +kernel
theorem certified59 : Nat.Prime 59 := by decide +kernel
theorem certified61 : Nat.Prime 61 := by decide +kernel
theorem certified79 : Nat.Prime 79 := by decide +kernel
theorem certified83 : Nat.Prime 83 := by decide +kernel
theorem certified89 : Nat.Prime 89 := by decide +kernel
theorem certified137 : Nat.Prime 137 := prime_from_table 137 3 8 (by decide) (by decide) [2,2,2,17] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified17) (by decide +kernel) (by decide +kernel)
theorem certified3 : Nat.Prime 3 := by decide +kernel
theorem certified163 : Nat.Prime 163 := prime_from_table 163 2 8 (by decide) (by decide) [2,3,3,3,3] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified3) (by decide +kernel) (by decide +kernel)
theorem certified167 : Nat.Prime 167 := prime_from_table 167 5 8 (by decide) (by decide) [2,83] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified83) (by decide +kernel) (by decide +kernel)
theorem certified229 : Nat.Prime 229 := prime_from_table 229 6 8 (by decide) (by decide) [2,2,3,19] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified19) (by decide +kernel) (by decide +kernel)
theorem certified239 : Nat.Prime 239 := prime_from_table 239 7 8 (by decide) (by decide) [2,7,17] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified7
    · exact certified17) (by decide +kernel) (by decide +kernel)
theorem certified241 : Nat.Prime 241 := prime_from_table 241 7 8 (by decide) (by decide) [2,2,2,2,3,5] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified5) (by decide +kernel) (by decide +kernel)
theorem certified43 : Nat.Prime 43 := by decide +kernel
theorem certified173 : Nat.Prime 173 := prime_from_table 173 2 8 (by decide) (by decide) [2,2,43] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified43) (by decide +kernel) (by decide +kernel)
theorem certified347 : Nat.Prime 347 := prime_from_table 347 2 9 (by decide) (by decide) [2,173] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified173) (by decide +kernel) (by decide +kernel)
theorem certified353 : Nat.Prime 353 := prime_from_table 353 3 9 (by decide) (by decide) [2,2,2,2,2,11] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified11) (by decide +kernel) (by decide +kernel)
theorem certified461 : Nat.Prime 461 := prime_from_table 461 2 9 (by decide) (by decide) [2,2,5,23] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified23) (by decide +kernel) (by decide +kernel)
theorem certified521 : Nat.Prime 521 := prime_from_table 521 3 10 (by decide) (by decide) [2,2,2,5,13] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified13) (by decide +kernel) (by decide +kernel)
theorem certified107 : Nat.Prime 107 := by decide +kernel
theorem certified643 : Nat.Prime 643 := prime_from_table 643 11 10 (by decide) (by decide) [2,3,107] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified107) (by decide +kernel) (by decide +kernel)
theorem certified179 : Nat.Prime 179 := prime_from_table 179 2 8 (by decide) (by decide) [2,89] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified89) (by decide +kernel) (by decide +kernel)
theorem certified359 : Nat.Prime 359 := prime_from_table 359 7 9 (by decide) (by decide) [2,179] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified179) (by decide +kernel) (by decide +kernel)
theorem certified719 : Nat.Prime 719 := prime_from_table 719 11 10 (by decide) (by decide) [2,359] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified359) (by decide +kernel) (by decide +kernel)
theorem certified947 : Nat.Prime 947 := prime_from_table 947 2 10 (by decide) (by decide) [2,11,43] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified11
    · exact certified43) (by decide +kernel) (by decide +kernel)
theorem certified1153 : Nat.Prime 1153 := prime_from_table 1153 5 11 (by decide) (by decide) [2,2,2,2,2,2,2,3,3] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3) (by decide +kernel) (by decide +kernel)
theorem certified1439 : Nat.Prime 1439 := prime_from_table 1439 7 11 (by decide) (by decide) [2,719] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified719) (by decide +kernel) (by decide +kernel)
theorem certified2053 : Nat.Prime 2053 := prime_from_table 2053 2 12 (by decide) (by decide) [2,2,3,3,3,19] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified19) (by decide +kernel) (by decide +kernel)
theorem certified2251 : Nat.Prime 2251 := prime_from_table 2251 7 12 (by decide) (by decide) [2,3,3,5,5,5] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified5
    · exact certified5
    · exact certified5) (by decide +kernel) (by decide +kernel)
theorem certified3511 : Nat.Prime 3511 := prime_from_table 3511 7 12 (by decide) (by decide) [2,3,3,3,5,13] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified5
    · exact certified13) (by decide +kernel) (by decide +kernel)
theorem certified73 : Nat.Prime 73 := by decide +kernel
theorem certified4673 : Nat.Prime 4673 := prime_from_table 4673 3 13 (by decide) (by decide) [2,2,2,2,2,2,73] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified73) (by decide +kernel) (by decide +kernel)
theorem certified6803 : Nat.Prime 6803 := prime_from_table 6803 2 13 (by decide) (by decide) [2,19,179] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified19
    · exact certified179) (by decide +kernel) (by decide +kernel)
theorem certified7321 : Nat.Prime 7321 := prime_from_table 7321 7 13 (by decide) (by decide) [2,2,2,3,5,61] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified61) (by decide +kernel) (by decide +kernel)
theorem certified5303 : Nat.Prime 5303 := prime_from_table 5303 5 13 (by decide) (by decide) [2,11,241] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified11
    · exact certified241) (by decide +kernel) (by decide +kernel)
theorem certified10607 : Nat.Prime 10607 := prime_from_table 10607 5 14 (by decide) (by decide) [2,5303] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified5303) (by decide +kernel) (by decide +kernel)
theorem certified1069 : Nat.Prime 1069 := prime_from_table 1069 6 11 (by decide) (by decide) [2,2,3,89] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified89) (by decide +kernel) (by decide +kernel)
theorem certified10691 : Nat.Prime 10691 := prime_from_table 10691 2 14 (by decide) (by decide) [2,5,1069] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified1069) (by decide +kernel) (by decide +kernel)
theorem certified71 : Nat.Prime 71 := by decide +kernel
theorem certified12071 : Nat.Prime 12071 := prime_from_table 12071 11 14 (by decide) (by decide) [2,5,17,71] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified17
    · exact certified71) (by decide +kernel) (by decide +kernel)
theorem certified149 : Nat.Prime 149 := prime_from_table 149 2 8 (by decide) (by decide) [2,2,37] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified37) (by decide +kernel) (by decide +kernel)
theorem certified12517 : Nat.Prime 12517 := prime_from_table 12517 6 14 (by decide) (by decide) [2,2,3,7,149] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified7
    · exact certified149) (by decide +kernel) (by decide +kernel)
theorem certified12853 : Nat.Prime 12853 := prime_from_table 12853 5 14 (by decide) (by decide) [2,2,3,3,3,7,17] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified7
    · exact certified17) (by decide +kernel) (by decide +kernel)
theorem certified2339 : Nat.Prime 2339 := prime_from_table 2339 2 12 (by decide) (by decide) [2,7,167] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified7
    · exact certified167) (by decide +kernel) (by decide +kernel)
theorem certified18713 : Nat.Prime 18713 := prime_from_table 18713 3 15 (by decide) (by decide) [2,2,2,2339] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2339) (by decide +kernel) (by decide +kernel)
theorem certified3307 : Nat.Prime 3307 := prime_from_table 3307 2 12 (by decide) (by decide) [2,3,19,29] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified19
    · exact certified29) (by decide +kernel) (by decide +kernel)
theorem certified19843 : Nat.Prime 19843 := prime_from_table 19843 19 15 (by decide) (by decide) [2,3,3307] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3307) (by decide +kernel) (by decide +kernel)
theorem certified20231 : Nat.Prime 20231 := prime_from_table 20231 29 15 (by decide) (by decide) [2,5,7,17,17] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified7
    · exact certified17
    · exact certified17) (by decide +kernel) (by decide +kernel)
theorem certified739 : Nat.Prime 739 := prime_from_table 739 3 10 (by decide) (by decide) [2,3,3,41] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified41) (by decide +kernel) (by decide +kernel)
theorem certified20693 : Nat.Prime 20693 := prime_from_table 20693 2 15 (by decide) (by decide) [2,2,7,739] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified7
    · exact certified739) (by decide +kernel) (by decide +kernel)
theorem certified1013 : Nat.Prime 1013 := prime_from_table 1013 3 10 (by decide) (by decide) [2,2,11,23] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified11
    · exact certified23) (by decide +kernel) (by decide +kernel)
theorem certified6079 : Nat.Prime 6079 := prime_from_table 6079 17 13 (by decide) (by decide) [2,3,1013] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified1013) (by decide +kernel) (by decide +kernel)
theorem certified24317 : Nat.Prime 24317 := prime_from_table 24317 2 15 (by decide) (by decide) [2,2,6079] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified6079) (by decide +kernel) (by decide +kernel)
theorem certified29231 : Nat.Prime 29231 := prime_from_table 29231 13 15 (by decide) (by decide) [2,5,37,79] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified37
    · exact certified79) (by decide +kernel) (by decide +kernel)
theorem certified1277 : Nat.Prime 1277 := prime_from_table 1277 2 11 (by decide) (by decide) [2,2,11,29] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified11
    · exact certified29) (by decide +kernel) (by decide +kernel)
theorem certified33203 : Nat.Prime 33203 := prime_from_table 33203 2 16 (by decide) (by decide) [2,13,1277] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified13
    · exact certified1277) (by decide +kernel) (by decide +kernel)
theorem certified97 : Nat.Prime 97 := by decide +kernel
theorem certified1553 : Nat.Prime 1553 := prime_from_table 1553 3 11 (by decide) (by decide) [2,2,2,2,97] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified97) (by decide +kernel) (by decide +kernel)
theorem certified49697 : Nat.Prime 49697 := prime_from_table 49697 3 16 (by decide) (by decide) [2,2,2,2,2,1553] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified1553) (by decide +kernel) (by decide +kernel)
theorem certified13399 : Nat.Prime 13399 := prime_from_table 13399 3 14 (by decide) (by decide) [2,3,7,11,29] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified7
    · exact certified11
    · exact certified29) (by decide +kernel) (by decide +kernel)
theorem certified53597 : Nat.Prime 53597 := prime_from_table 53597 2 16 (by decide) (by decide) [2,2,13399] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified13399) (by decide +kernel) (by decide +kernel)
theorem certified67411 : Nat.Prime 67411 := prime_from_table 67411 2 17 (by decide) (by decide) [2,3,3,5,7,107] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified5
    · exact certified7
    · exact certified107) (by decide +kernel) (by decide +kernel)
theorem certified401 : Nat.Prime 401 := prime_from_table 401 3 9 (by decide) (by decide) [2,2,2,2,5,5] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified5) (by decide +kernel) (by decide +kernel)
theorem certified10427 : Nat.Prime 10427 := prime_from_table 10427 2 14 (by decide) (by decide) [2,13,401] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified13
    · exact certified401) (by decide +kernel) (by decide +kernel)
theorem certified83417 : Nat.Prime 83417 := prime_from_table 83417 3 17 (by decide) (by decide) [2,2,2,10427] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified10427) (by decide +kernel) (by decide +kernel)
theorem certified168541 : Nat.Prime 168541 := prime_from_table 168541 2 18 (by decide) (by decide) [2,2,3,5,53,53] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified53
    · exact certified53) (by decide +kernel) (by decide +kernel)
theorem certified317 : Nat.Prime 317 := prime_from_table 317 2 9 (by decide) (by decide) [2,2,79] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified79) (by decide +kernel) (by decide +kernel)
theorem certified463 : Nat.Prime 463 := prime_from_table 463 3 9 (by decide) (by decide) [2,3,7,11] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified7
    · exact certified11) (by decide +kernel) (by decide +kernel)
theorem certified293543 : Nat.Prime 293543 := prime_from_table 293543 5 19 (by decide) (by decide) [2,317,463] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified317
    · exact certified463) (by decide +kernel) (by decide +kernel)
theorem certified139 : Nat.Prime 139 := prime_from_table 139 2 8 (by decide) (by decide) [2,3,23] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified23) (by decide +kernel) (by decide +kernel)
theorem certified6673 : Nat.Prime 6673 := prime_from_table 6673 5 13 (by decide) (by decide) [2,2,2,2,3,139] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified139) (by decide +kernel) (by decide +kernel)
theorem certified26693 : Nat.Prime 26693 := prime_from_table 26693 2 15 (by decide) (by decide) [2,2,6673] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified6673) (by decide +kernel) (by decide +kernel)
theorem certified320317 : Nat.Prime 320317 := prime_from_table 320317 5 19 (by decide) (by decide) [2,2,3,26693] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified26693) (by decide +kernel) (by decide +kernel)
theorem certified727 : Nat.Prime 727 := prime_from_table 727 5 10 (by decide) (by decide) [2,3,11,11] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified11
    · exact certified11) (by decide +kernel) (by decide +kernel)
theorem certified325697 : Nat.Prime 325697 := prime_from_table 325697 3 19 (by decide) (by decide) [2,2,2,2,2,2,7,727] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified7
    · exact certified727) (by decide +kernel) (by decide +kernel)
theorem certified457 : Nat.Prime 457 := prime_from_table 457 13 9 (by decide) (by decide) [2,2,2,3,19] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified19) (by decide +kernel) (by decide +kernel)
theorem certified429581 : Nat.Prime 429581 := prime_from_table 429581 3 19 (by decide) (by decide) [2,2,5,47,457] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified47
    · exact certified457) (by decide +kernel) (by decide +kernel)
theorem certified113 : Nat.Prime 113 := by decide +kernel
theorem certified72547 : Nat.Prime 72547 := prime_from_table 72547 2 17 (by decide) (by decide) [2,3,107,113] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified107
    · exact certified113) (by decide +kernel) (by decide +kernel)
theorem certified435283 : Nat.Prime 435283 := prime_from_table 435283 2 19 (by decide) (by decide) [2,3,72547] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified72547) (by decide +kernel) (by decide +kernel)
theorem certified109 : Nat.Prime 109 := by decide +kernel
theorem certified682777 : Nat.Prime 682777 := prime_from_table 682777 5 20 (by decide) (by decide) [2,2,2,3,3,3,29,109] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified29
    · exact certified109) (by decide +kernel) (by decide +kernel)
theorem certified763417 : Nat.Prime 763417 := prime_from_table 763417 5 20 (by decide) (by decide) [2,2,2,3,3,23,461] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified23
    · exact certified461) (by decide +kernel) (by decide +kernel)
theorem certified11833 : Nat.Prime 11833 := prime_from_table 11833 5 14 (by decide) (by decide) [2,2,2,3,17,29] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified17
    · exact certified29) (by decide +kernel) (by decide +kernel)
theorem certified1490959 : Nat.Prime 1490959 := prime_from_table 1490959 7 21 (by decide) (by decide) [2,3,3,7,11833] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified7
    · exact certified11833) (by decide +kernel) (by decide +kernel)
theorem certified379 : Nat.Prime 379 := prime_from_table 379 2 9 (by decide) (by decide) [2,3,3,3,7] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified7) (by decide +kernel) (by decide +kernel)
theorem certified1129 : Nat.Prime 1129 := prime_from_table 1129 11 11 (by decide) (by decide) [2,2,2,3,47] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified47) (by decide +kernel) (by decide +kernel)
theorem certified2567347 : Nat.Prime 2567347 := prime_from_table 2567347 2 22 (by decide) (by decide) [2,3,379,1129] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified379
    · exact certified1129) (by decide +kernel) (by decide +kernel)
theorem certified571 : Nat.Prime 571 := prime_from_table 571 3 10 (by decide) (by decide) [2,3,5,19] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified19) (by decide +kernel) (by decide +kernel)
theorem certified26267 : Nat.Prime 26267 := prime_from_table 26267 2 15 (by decide) (by decide) [2,23,571] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified23
    · exact certified571) (by decide +kernel) (by decide +kernel)
theorem certified2574167 : Nat.Prime 2574167 := prime_from_table 2574167 5 22 (by decide) (by decide) [2,7,7,26267] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified7
    · exact certified7
    · exact certified26267) (by decide +kernel) (by decide +kernel)
theorem certified3014747 : Nat.Prime 3014747 := prime_from_table 3014747 5 22 (by decide) (by decide) [2,7,17,53,239] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified7
    · exact certified17
    · exact certified53
    · exact certified239) (by decide +kernel) (by decide +kernel)
theorem certified1061 : Nat.Prime 1061 := prime_from_table 1061 2 11 (by decide) (by decide) [2,2,5,53] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified53) (by decide +kernel) (by decide +kernel)
theorem certified31 : Nat.Prime 31 := by decide +kernel
theorem certified4144267 : Nat.Prime 4144267 := prime_from_table 4144267 2 22 (by decide) (by decide) [2,3,3,7,31,1061] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified7
    · exact certified31
    · exact certified1061) (by decide +kernel) (by decide +kernel)
theorem certified971 : Nat.Prime 971 := prime_from_table 971 6 10 (by decide) (by decide) [2,5,97] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified97) (by decide +kernel) (by decide +kernel)
theorem certified541 : Nat.Prime 541 := prime_from_table 541 2 10 (by decide) (by decide) [2,2,3,3,3,5] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified5) (by decide +kernel) (by decide +kernel)
theorem certified4202489 : Nat.Prime 4202489 := prime_from_table 4202489 3 23 (by decide) (by decide) [2,2,2,541,971] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified541
    · exact certified971) (by decide +kernel) (by decide +kernel)
theorem certified131 : Nat.Prime 131 := prime_from_table 131 2 8 (by decide) (by decide) [2,5,13] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified13) (by decide +kernel) (by decide +kernel)
theorem certified263 : Nat.Prime 263 := prime_from_table 263 5 9 (by decide) (by decide) [2,131] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified131) (by decide +kernel) (by decide +kernel)
theorem certified6649693 : Nat.Prime 6649693 := prime_from_table 6649693 2 23 (by decide) (by decide) [2,2,3,7,7,43,263] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified7
    · exact certified7
    · exact certified43
    · exact certified263) (by decide +kernel) (by decide +kernel)
theorem certified547 : Nat.Prime 547 := prime_from_table 547 2 10 (by decide) (by decide) [2,3,7,13] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified7
    · exact certified13) (by decide +kernel) (by decide +kernel)
theorem certified6879073 : Nat.Prime 6879073 := prime_from_table 6879073 5 23 (by decide) (by decide) [2,2,2,2,2,3,131,547] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified131
    · exact certified547) (by decide +kernel) (by decide +kernel)
theorem certified577 : Nat.Prime 577 := prime_from_table 577 5 10 (by decide) (by decide) [2,2,2,2,2,2,3,3] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3) (by decide +kernel) (by decide +kernel)
theorem certified7353289 : Nat.Prime 7353289 := prime_from_table 7353289 17 23 (by decide) (by decide) [2,2,2,3,3,3,59,577] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified59
    · exact certified577) (by decide +kernel) (by decide +kernel)
theorem certified181 : Nat.Prime 181 := prime_from_table 181 2 8 (by decide) (by decide) [2,2,3,3,5] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified5) (by decide +kernel) (by decide +kernel)
theorem certified10993217 : Nat.Prime 10993217 := prime_from_table 10993217 3 24 (by decide) (by decide) [2,2,2,2,2,2,13,73,181] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified13
    · exact certified73
    · exact certified181) (by decide +kernel) (by decide +kernel)
theorem certified1196873 : Nat.Prime 1196873 := prime_from_table 1196873 3 21 (by decide) (by decide) [2,2,2,41,41,89] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified41
    · exact certified41
    · exact certified89) (by decide +kernel) (by decide +kernel)
theorem certified67024889 : Nat.Prime 67024889 := prime_from_table 67024889 3 26 (by decide) (by decide) [2,2,2,7,1196873] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified7
    · exact certified1196873) (by decide +kernel) (by decide +kernel)
theorem certified168836929 : Nat.Prime 168836929 := prime_from_table 168836929 19 28 (by decide) (by decide) [2,2,2,2,2,2,3,13,17,23,173] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified13
    · exact certified17
    · exact certified23
    · exact certified173) (by decide +kernel) (by decide +kernel)
theorem certified264111511 : Nat.Prime 264111511 := prime_from_table 264111511 11 28 (by decide) (by decide) [2,3,5,13,13,113,461] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified13
    · exact certified13
    · exact certified113
    · exact certified461) (by decide +kernel) (by decide +kernel)
theorem certified1579 : Nat.Prime 1579 := prime_from_table 1579 3 11 (by decide) (by decide) [2,3,263] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified263) (by decide +kernel) (by decide +kernel)
theorem certified4943 : Nat.Prime 4943 := prime_from_table 4943 7 13 (by decide) (by decide) [2,7,353] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified7
    · exact certified353) (by decide +kernel) (by decide +kernel)
theorem certified671229743 : Nat.Prime 671229743 := prime_from_table 671229743 5 30 (by decide) (by decide) [2,43,1579,4943] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified43
    · exact certified1579
    · exact certified4943) (by decide +kernel) (by decide +kernel)
theorem certified293 : Nat.Prime 293 := prime_from_table 293 2 9 (by decide) (by decide) [2,2,73] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified73) (by decide +kernel) (by decide +kernel)
theorem certified1759 : Nat.Prime 1759 := prime_from_table 1759 6 11 (by decide) (by decide) [2,3,293] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified293) (by decide +kernel) (by decide +kernel)
theorem certified31663 : Nat.Prime 31663 := prime_from_table 31663 3 15 (by decide) (by decide) [2,3,3,1759] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified1759) (by decide +kernel) (by decide +kernel)
theorem certified506609 : Nat.Prime 506609 := prime_from_table 506609 3 19 (by decide) (by decide) [2,2,2,2,31663] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified31663) (by decide +kernel) (by decide +kernel)
theorem certified223 : Nat.Prime 223 := prime_from_table 223 3 8 (by decide) (by decide) [2,3,37] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified37) (by decide +kernel) (by decide +kernel)
theorem certified677842843 : Nat.Prime 677842843 := prime_from_table 677842843 5 30 (by decide) (by decide) [2,3,223,506609] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified223
    · exact certified506609) (by decide +kernel) (by decide +kernel)
theorem certified151 : Nat.Prime 151 := prime_from_table 151 6 8 (by decide) (by decide) [2,3,5,5] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified5) (by decide +kernel) (by decide +kernel)
theorem certified1511 : Nat.Prime 1511 := prime_from_table 1511 11 11 (by decide) (by decide) [2,5,151] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified151) (by decide +kernel) (by decide +kernel)
theorem certified48353 : Nat.Prime 48353 := prime_from_table 48353 3 16 (by decide) (by decide) [2,2,2,2,2,1511] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified1511) (by decide +kernel) (by decide +kernel)
theorem certified157 : Nat.Prime 157 := prime_from_table 157 5 8 (by decide) (by decide) [2,2,3,13] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified13) (by decide +kernel) (by decide +kernel)
theorem certified2596265983 : Nat.Prime 2596265983 := prime_from_table 2596265983 3 32 (by decide) (by decide) [2,3,3,19,157,48353] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified19
    · exact certified157
    · exact certified48353) (by decide +kernel) (by decide +kernel)
theorem certified251 : Nat.Prime 251 := prime_from_table 251 6 8 (by decide) (by decide) [2,5,5,5] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified5
    · exact certified5) (by decide +kernel) (by decide +kernel)
theorem certified20519251 : Nat.Prime 20519251 := prime_from_table 20519251 10 25 (by decide) (by decide) [2,3,5,5,5,109,251] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified5
    · exact certified5
    · exact certified109
    · exact certified251) (by decide +kernel) (by decide +kernel)
theorem certified479 : Nat.Prime 479 := prime_from_table 479 13 9 (by decide) (by decide) [2,239] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified239) (by decide +kernel) (by decide +kernel)
theorem certified19657442459 : Nat.Prime 19657442459 := prime_from_table 19657442459 2 35 (by decide) (by decide) [2,479,20519251] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified479
    · exact certified20519251) (by decide +kernel) (by decide +kernel)
theorem certified3719981 : Nat.Prime 3719981 := prime_from_table 3719981 2 22 (by decide) (by decide) [2,2,5,11,37,457] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified11
    · exact certified37
    · exact certified457) (by decide +kernel) (by decide +kernel)
theorem certified27520419439 : Nat.Prime 27520419439 := prime_from_table 27520419439 7 35 (by decide) (by decide) [2,3,3,3,137,3719981] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified137
    · exact certified3719981) (by decide +kernel) (by decide +kernel)
theorem certified313 : Nat.Prime 313 := prime_from_table 313 10 9 (by decide) (by decide) [2,2,2,3,13] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified13) (by decide +kernel) (by decide +kernel)
theorem certified1879 : Nat.Prime 1879 := prime_from_table 1879 6 11 (by decide) (by decide) [2,3,313] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified313) (by decide +kernel) (by decide +kernel)
theorem certified7517 : Nat.Prime 7517 := prime_from_table 7517 2 13 (by decide) (by decide) [2,2,1879] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified1879) (by decide +kernel) (by decide +kernel)
theorem certified105239 : Nat.Prime 105239 := prime_from_table 105239 14 17 (by decide) (by decide) [2,7,7517] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified7
    · exact certified7517) (by decide +kernel) (by decide +kernel)
theorem certified227 : Nat.Prime 227 := prime_from_table 227 2 8 (by decide) (by decide) [2,113] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified113) (by decide +kernel) (by decide +kernel)
theorem certified27520419457 : Nat.Prime 27520419457 := prime_from_table 27520419457 5 35 (by decide) (by decide) [2,2,2,2,2,2,2,3,3,227,105239] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified227
    · exact certified105239) (by decide +kernel) (by decide +kernel)
theorem certified641 : Nat.Prime 641 := prime_from_table 641 3 10 (by decide) (by decide) [2,2,2,2,2,2,2,5] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified5) (by decide +kernel) (by decide +kernel)
theorem certified12037 : Nat.Prime 12037 := prime_from_table 12037 5 14 (by decide) (by decide) [2,2,3,17,59] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified17
    · exact certified59) (by decide +kernel) (by decide +kernel)
theorem certified137602096979 : Nat.Prime 137602096979 := prime_from_table 137602096979 2 38 (by decide) (by decide) [2,37,241,641,12037] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified37
    · exact certified241
    · exact certified641
    · exact certified12037) (by decide +kernel) (by decide +kernel)
theorem certified3889 : Nat.Prime 3889 := prime_from_table 3889 11 12 (by decide) (by decide) [2,2,2,2,3,3,3,3,3] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified3) (by decide +kernel) (by decide +kernel)
theorem certified70003 : Nat.Prime 70003 := prime_from_table 70003 2 17 (by decide) (by decide) [2,3,3,3889] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3889) (by decide +kernel) (by decide +kernel)
theorem certified13760209699 : Nat.Prime 13760209699 := prime_from_table 13760209699 2 34 (by decide) (by decide) [2,3,181,181,70003] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified181
    · exact certified181
    · exact certified70003) (by decide +kernel) (by decide +kernel)
theorem certified137602096991 : Nat.Prime 137602096991 := prime_from_table 137602096991 14 38 (by decide) (by decide) [2,5,13760209699] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified13760209699) (by decide +kernel) (by decide +kernel)
theorem certified137602097111 : Nat.Prime 137602097111 := prime_from_table 137602097111 13 38 (by decide) (by decide) [2,5,41,43,1579,4943] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified41
    · exact certified43
    · exact certified1579
    · exact certified4943) (by decide +kernel) (by decide +kernel)
theorem certified191027 : Nat.Prime 191027 := prime_from_table 191027 5 18 (by decide) (by decide) [2,11,19,457] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified11
    · exact certified19
    · exact certified457) (by decide +kernel) (by decide +kernel)
theorem certified677 : Nat.Prime 677 := prime_from_table 677 2 10 (by decide) (by decide) [2,2,13,13] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified13
    · exact certified13) (by decide +kernel) (by decide +kernel)
theorem certified517301117 : Nat.Prime 517301117 := prime_from_table 517301117 2 29 (by decide) (by decide) [2,2,677,191027] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified677
    · exact certified191027) (by decide +kernel) (by decide +kernel)
theorem certified137602097123 : Nat.Prime 137602097123 := prime_from_table 137602097123 2 38 (by decide) (by decide) [2,7,19,517301117] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified7
    · exact certified19
    · exact certified517301117) (by decide +kernel) (by decide +kernel)
theorem certified1801 : Nat.Prime 1801 := prime_from_table 1801 11 11 (by decide) (by decide) [2,2,2,3,3,5,5] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified5
    · exact certified5) (by decide +kernel) (by decide +kernel)
theorem certified28817 : Nat.Prime 28817 := prime_from_table 28817 3 15 (by decide) (by decide) [2,2,2,2,1801] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified1801) (by decide +kernel) (by decide +kernel)
theorem certified596879 : Nat.Prime 596879 := prime_from_table 596879 23 20 (by decide) (by decide) [2,29,41,251] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified29
    · exact certified41
    · exact certified251) (by decide +kernel) (by decide +kernel)
theorem certified68801048573 : Nat.Prime 68801048573 := prime_from_table 68801048573 2 37 (by decide) (by decide) [2,2,28817,596879] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified28817
    · exact certified596879) (by decide +kernel) (by decide +kernel)
theorem certified137602097147 : Nat.Prime 137602097147 := prime_from_table 137602097147 2 38 (by decide) (by decide) [2,68801048573] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified68801048573) (by decide +kernel) (by decide +kernel)
theorem certified137602097207 : Nat.Prime 137602097207 := prime_from_table 137602097207 7 38 (by decide) (by decide) [2,7,479,20519251] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified7
    · exact certified479
    · exact certified20519251) (by decide +kernel) (by decide +kernel)
theorem certified42187 : Nat.Prime 42187 := prime_from_table 42187 13 16 (by decide) (by decide) [2,3,79,89] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified79
    · exact certified89) (by decide +kernel) (by decide +kernel)
theorem certified7481 : Nat.Prime 7481 := prime_from_table 7481 6 13 (by decide) (by decide) [2,2,2,5,11,17] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified11
    · exact certified17) (by decide +kernel) (by decide +kernel)
theorem certified1630859 : Nat.Prime 1630859 := prime_from_table 1630859 2 21 (by decide) (by decide) [2,109,7481] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified109
    · exact certified7481) (by decide +kernel) (by decide +kernel)
theorem certified137602097267 : Nat.Prime 137602097267 := prime_from_table 137602097267 2 38 (by decide) (by decide) [2,42187,1630859] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified42187
    · exact certified1630859) (by decide +kernel) (by decide +kernel)
theorem certified127 : Nat.Prime 127 := prime_from_table 127 3 7 (by decide) (by decide) [2,3,3,7] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified7) (by decide +kernel) (by decide +kernel)
theorem certified179833 : Nat.Prime 179833 := prime_from_table 179833 5 18 (by decide) (by decide) [2,2,2,3,59,127] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified59
    · exact certified127) (by decide +kernel) (by decide +kernel)
theorem certified8317 : Nat.Prime 8317 := prime_from_table 8317 6 14 (by decide) (by decide) [2,2,3,3,3,7,11] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified7
    · exact certified11) (by decide +kernel) (by decide +kernel)
theorem certified382583 : Nat.Prime 382583 := prime_from_table 382583 5 19 (by decide) (by decide) [2,23,8317] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified23
    · exact certified8317) (by decide +kernel) (by decide +kernel)
theorem certified137602097279 : Nat.Prime 137602097279 := prime_from_table 137602097279 11 38 (by decide) (by decide) [2,179833,382583] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified179833
    · exact certified382583) (by decide +kernel) (by decide +kernel)
theorem certified3463 : Nat.Prime 3463 := prime_from_table 3463 3 12 (by decide) (by decide) [2,3,577] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified577) (by decide +kernel) (by decide +kernel)
theorem certified1063 : Nat.Prime 1063 := prime_from_table 1063 3 11 (by decide) (by decide) [2,3,3,59] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified59) (by decide +kernel) (by decide +kernel)
theorem certified1965744247 : Nat.Prime 1965744247 := prime_from_table 1965744247 6 31 (by decide) (by decide) [2,3,89,1063,3463] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified89
    · exact certified1063
    · exact certified3463) (by decide +kernel) (by decide +kernel)
theorem certified137602097291 : Nat.Prime 137602097291 := prime_from_table 137602097291 2 38 (by decide) (by decide) [2,5,7,1965744247] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified7
    · exact certified1965744247) (by decide +kernel) (by decide +kernel)
theorem certified331 : Nat.Prime 331 := prime_from_table 331 3 9 (by decide) (by decide) [2,3,5,11] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified11) (by decide +kernel) (by decide +kernel)
theorem certified7283 : Nat.Prime 7283 := prime_from_table 7283 2 13 (by decide) (by decide) [2,11,331] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified11
    · exact certified331) (by decide +kernel) (by decide +kernel)
theorem certified18105539 : Nat.Prime 18105539 := prime_from_table 18105539 2 25 (by decide) (by decide) [2,11,113,7283] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified11
    · exact certified113
    · exact certified7283) (by decide +kernel) (by decide +kernel)
theorem certified144844313 : Nat.Prime 144844313 := prime_from_table 144844313 3 28 (by decide) (by decide) [2,2,2,18105539] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified18105539) (by decide +kernel) (by decide +kernel)
theorem certified137602097351 : Nat.Prime 137602097351 := prime_from_table 137602097351 11 38 (by decide) (by decide) [2,5,5,19,144844313] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified5
    · exact certified19
    · exact certified144844313) (by decide +kernel) (by decide +kernel)
theorem certified617 : Nat.Prime 617 := prime_from_table 617 3 10 (by decide) (by decide) [2,2,2,7,11] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified7
    · exact certified11) (by decide +kernel) (by decide +kernel)
theorem certified1117 : Nat.Prime 1117 := prime_from_table 1117 2 11 (by decide) (by decide) [2,2,3,3,31] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified31) (by decide +kernel) (by decide +kernel)
theorem certified99829 : Nat.Prime 99829 := prime_from_table 99829 2 17 (by decide) (by decide) [2,2,3,3,47,59] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified47
    · exact certified59) (by decide +kernel) (by decide +kernel)
theorem certified137602097363 : Nat.Prime 137602097363 := prime_from_table 137602097363 2 38 (by decide) (by decide) [2,617,1117,99829] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified617
    · exact certified1117
    · exact certified99829) (by decide +kernel) (by decide +kernel)
theorem sf275204193958 : Squarefree 275204193958 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602096979)).mpr ⟨certified2.squarefree,certified137602096979.squarefree⟩
theorem sf275204193970 : Squarefree 275204193970 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602096985)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 27520419397)).mpr ⟨certified5.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 10691 2574167)).mpr ⟨certified10691.squarefree,certified2574167.squarefree⟩⟩⟩
theorem sf275204193982 : Squarefree 275204193982 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602096991)).mpr ⟨certified2.squarefree,certified137602096991.squarefree⟩
theorem sf275204194090 : Squarefree 275204194090 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097045)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 27520419409)).mpr ⟨certified5.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 7 3931488487)).mpr ⟨certified7.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 12071 325697)).mpr ⟨certified12071.squarefree,certified325697.squarefree⟩⟩⟩⟩
theorem sf275204194102 : Squarefree 275204194102 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097051)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 17 8094241003)).mpr ⟨certified17.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 167 48468509)).mpr ⟨certified167.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 719 67411)).mpr ⟨certified719.squarefree,certified67411.squarefree⟩⟩⟩⟩
theorem sf275204194114 : Squarefree 275204194114 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097057)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 18713 7353289)).mpr ⟨certified18713.squarefree,certified7353289.squarefree⟩⟩
theorem sf275204194126 : Squarefree 275204194126 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097063)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 61 2255772083)).mpr ⟨certified61.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 79 28554077)).mpr ⟨certified79.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 1439 19843)).mpr ⟨certified1439.squarefree,certified19843.squarefree⟩⟩⟩⟩
theorem sf275204194138 : Squarefree 275204194138 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097069)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 41 3356148709)).mpr ⟨certified41.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2251 1490959)).mpr ⟨certified2251.squarefree,certified1490959.squarefree⟩⟩⟩
theorem sf275204194186 : Squarefree 275204194186 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097093)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 643 214000151)).mpr ⟨certified643.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 7321 29231)).mpr ⟨certified7321.squarefree,certified29231.squarefree⟩⟩⟩
theorem sf275204194198 : Squarefree 275204194198 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097099)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 53 2596265983)).mpr ⟨certified53.squarefree,certified2596265983.squarefree⟩⟩
theorem sf275204194222 : Squarefree 275204194222 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097111)).mpr ⟨certified2.squarefree,certified137602097111.squarefree⟩
theorem sf275204194234 : Squarefree 275204194234 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097117)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2053 67024889)).mpr ⟨certified2053.squarefree,certified67024889.squarefree⟩⟩
theorem sf275204194246 : Squarefree 275204194246 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097123)).mpr ⟨certified2.squarefree,certified137602097123.squarefree⟩
theorem sf275204194258 : Squarefree 275204194258 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097129)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 7 19657442447)).mpr ⟨certified7.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 29 677842843)).mpr ⟨certified29.squarefree,certified677842843.squarefree⟩⟩⟩
theorem sf275204194270 : Squarefree 275204194270 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097135)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 27520419427)).mpr ⟨certified5.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 163 168836929)).mpr ⟨certified163.squarefree,certified168836929.squarefree⟩⟩⟩
theorem sf275204194282 : Squarefree 275204194282 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097141)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 19 7242215639)).mpr ⟨certified19.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 10607 682777)).mpr ⟨certified10607.squarefree,certified682777.squarefree⟩⟩⟩
theorem sf275204194294 : Squarefree 275204194294 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097147)).mpr ⟨certified2.squarefree,certified137602097147.squarefree⟩
theorem sf275204194318 : Squarefree 275204194318 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097159)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 53597 2567347)).mpr ⟨certified53597.squarefree,certified2567347.squarefree⟩⟩
theorem sf275204194330 : Squarefree 275204194330 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097165)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 27520419433)).mpr ⟨certified5.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 13 2116955341)).mpr ⟨certified13.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 47 45041603)).mpr ⟨certified47.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 59 763417)).mpr ⟨certified59.squarefree,certified763417.squarefree⟩⟩⟩⟩⟩
theorem sf275204194342 : Squarefree 275204194342 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097171)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 7 19657442453)).mpr ⟨certified7.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 11 1787040223)).mpr ⟨certified11.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 23 77697401)).mpr ⟨certified23.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 461 168541)).mpr ⟨certified461.squarefree,certified168541.squarefree⟩⟩⟩⟩⟩
theorem sf275204194354 : Squarefree 275204194354 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097177)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 320317 429581)).mpr ⟨certified320317.squarefree,certified429581.squarefree⟩⟩
theorem sf275204194378 : Squarefree 275204194378 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097189)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 12517 10993217)).mpr ⟨certified12517.squarefree,certified10993217.squarefree⟩⟩
theorem sf275204194390 : Squarefree 275204194390 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097195)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 27520419439)).mpr ⟨certified5.squarefree,certified27520419439.squarefree⟩⟩
theorem sf275204194402 : Squarefree 275204194402 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097201)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 33203 4144267)).mpr ⟨certified33203.squarefree,certified4144267.squarefree⟩⟩
theorem sf275204194414 : Squarefree 275204194414 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097207)).mpr ⟨certified2.squarefree,certified137602097207.squarefree⟩
theorem sf275204194426 : Squarefree 275204194426 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097213)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 7 19657442459)).mpr ⟨certified7.squarefree,certified19657442459.squarefree⟩⟩
theorem sf275204194438 : Squarefree 275204194438 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097219)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 83 1657856593)).mpr ⟨certified83.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 241 6879073)).mpr ⟨certified241.squarefree,certified6879073.squarefree⟩⟩⟩
theorem sf275204194462 : Squarefree 275204194462 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097231)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 521 264111511)).mpr ⟨certified521.squarefree,certified264111511.squarefree⟩⟩
theorem sf275204194474 : Squarefree 275204194474 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097237)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 11 12509281567)).mpr ⟨certified11.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 37 338088691)).mpr ⟨certified37.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 6803 49697)).mpr ⟨certified6803.squarefree,certified49697.squarefree⟩⟩⟩⟩
theorem sf275204194486 : Squarefree 275204194486 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097243)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 13 10584776711)).mpr ⟨certified13.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 24317 435283)).mpr ⟨certified24317.squarefree,certified435283.squarefree⟩⟩⟩
theorem sf275204194498 : Squarefree 275204194498 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097249)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 20693 6649693)).mpr ⟨certified20693.squarefree,certified6649693.squarefree⟩⟩
theorem sf275204194510 : Squarefree 275204194510 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097255)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 27520419451)).mpr ⟨certified5.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 7 3931488493)).mpr ⟨certified7.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 17 231264029)).mpr ⟨certified17.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 19 12171791)).mpr ⟨certified19.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 947 12853)).mpr ⟨certified947.squarefree,certified12853.squarefree⟩⟩⟩⟩⟩⟩
theorem sf275204194534 : Squarefree 275204194534 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097267)).mpr ⟨certified2.squarefree,certified137602097267.squarefree⟩
theorem sf275204194546 : Squarefree 275204194546 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097273)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 353 389807641)).mpr ⟨certified353.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 4673 83417)).mpr ⟨certified4673.squarefree,certified83417.squarefree⟩⟩⟩
theorem sf275204194558 : Squarefree 275204194558 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097279)).mpr ⟨certified2.squarefree,certified137602097279.squarefree⟩
theorem sf275204194570 : Squarefree 275204194570 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097285)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 27520419457)).mpr ⟨certified5.squarefree,certified27520419457.squarefree⟩⟩
theorem sf275204194582 : Squarefree 275204194582 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097291)).mpr ⟨certified2.squarefree,certified137602097291.squarefree⟩
theorem sf275204194618 : Squarefree 275204194618 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097309)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 23 5982699883)).mpr ⟨certified23.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 89 67221347)).mpr ⟨certified89.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 229 293543)).mpr ⟨certified229.squarefree,certified293543.squarefree⟩⟩⟩⟩
theorem sf275204194630 : Squarefree 275204194630 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097315)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 27520419463)).mpr ⟨certified5.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 41 671229743)).mpr ⟨certified41.squarefree,certified671229743.squarefree⟩⟩⟩
theorem sf275204194642 : Squarefree 275204194642 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097321)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 13 10584776717)).mpr ⟨certified13.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3511 3014747)).mpr ⟨certified3511.squarefree,certified3014747.squarefree⟩⟩⟩
theorem sf275204194654 : Squarefree 275204194654 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097327)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 137 1004394871)).mpr ⟨certified137.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 239 4202489)).mpr ⟨certified239.squarefree,certified4202489.squarefree⟩⟩⟩
theorem sf275204194702 : Squarefree 275204194702 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097351)).mpr ⟨certified2.squarefree,certified137602097351.squarefree⟩
theorem sf275204194714 : Squarefree 275204194714 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097357)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 17 8094241021)).mpr ⟨certified17.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 347 23326343)).mpr ⟨certified347.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 1153 20231)).mpr ⟨certified1153.squarefree,certified20231.squarefree⟩⟩⟩⟩
theorem sf275204194726 : Squarefree 275204194726 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 137602097363)).mpr ⟨certified2.squarefree,certified137602097363.squarefree⟩
def primes : List ℕ := [137602096979,137602096991,137602097111,137602097123,137602097147,137602097207,137602097267,137602097279,137602097291,137602097351,137602097363]
theorem members_prime : ∀ p∈primes,Nat.Prime p := by
    intro u hu
    simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified137602096979
    · exact certified137602096991
    · exact certified137602097111
    · exact certified137602097123
    · exact certified137602097147
    · exact certified137602097207
    · exact certified137602097267
    · exact certified137602097279
    · exact certified137602097291
    · exact certified137602097351
    · exact certified137602097363
theorem good {p q : ℕ} (h : p∈primes) (h' : q∈primes) : Squarefree (p+q) := by
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at h h'
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf275204193958
    · exact sf275204193970
    · exact sf275204194090
    · exact sf275204194102
    · exact sf275204194126
    · exact sf275204194186
    · exact sf275204194246
    · exact sf275204194258
    · exact sf275204194270
    · exact sf275204194330
    · exact sf275204194342
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf275204193970
    · exact sf275204193982
    · exact sf275204194102
    · exact sf275204194114
    · exact sf275204194138
    · exact sf275204194198
    · exact sf275204194258
    · exact sf275204194270
    · exact sf275204194282
    · exact sf275204194342
    · exact sf275204194354
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf275204194090
    · exact sf275204194102
    · exact sf275204194222
    · exact sf275204194234
    · exact sf275204194258
    · exact sf275204194318
    · exact sf275204194378
    · exact sf275204194390
    · exact sf275204194402
    · exact sf275204194462
    · exact sf275204194474
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf275204194102
    · exact sf275204194114
    · exact sf275204194234
    · exact sf275204194246
    · exact sf275204194270
    · exact sf275204194330
    · exact sf275204194390
    · exact sf275204194402
    · exact sf275204194414
    · exact sf275204194474
    · exact sf275204194486
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf275204194126
    · exact sf275204194138
    · exact sf275204194258
    · exact sf275204194270
    · exact sf275204194294
    · exact sf275204194354
    · exact sf275204194414
    · exact sf275204194426
    · exact sf275204194438
    · exact sf275204194498
    · exact sf275204194510
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf275204194186
    · exact sf275204194198
    · exact sf275204194318
    · exact sf275204194330
    · exact sf275204194354
    · exact sf275204194414
    · exact sf275204194474
    · exact sf275204194486
    · exact sf275204194498
    · exact sf275204194558
    · exact sf275204194570
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf275204194246
    · exact sf275204194258
    · exact sf275204194378
    · exact sf275204194390
    · exact sf275204194414
    · exact sf275204194474
    · exact sf275204194534
    · exact sf275204194546
    · exact sf275204194558
    · exact sf275204194618
    · exact sf275204194630
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf275204194258
    · exact sf275204194270
    · exact sf275204194390
    · exact sf275204194402
    · exact sf275204194426
    · exact sf275204194486
    · exact sf275204194546
    · exact sf275204194558
    · exact sf275204194570
    · exact sf275204194630
    · exact sf275204194642
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf275204194270
    · exact sf275204194282
    · exact sf275204194402
    · exact sf275204194414
    · exact sf275204194438
    · exact sf275204194498
    · exact sf275204194558
    · exact sf275204194570
    · exact sf275204194582
    · exact sf275204194642
    · exact sf275204194654
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf275204194330
    · exact sf275204194342
    · exact sf275204194462
    · exact sf275204194474
    · exact sf275204194498
    · exact sf275204194558
    · exact sf275204194618
    · exact sf275204194630
    · exact sf275204194642
    · exact sf275204194702
    · exact sf275204194714
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf275204194342
    · exact sf275204194354
    · exact sf275204194474
    · exact sf275204194486
    · exact sf275204194510
    · exact sf275204194570
    · exact sf275204194630
    · exact sf275204194642
    · exact sf275204194654
    · exact sf275204194714
    · exact sf275204194726
def divisor (i : ℕ) : ℕ := (if i<192 then (if i<96 then (if i<48 then (if i<24 then (if i<12 then (if i<6 then (if i<3 then (if i<1 then 0 else (if i<2 then 2 else 43)) else (if i<4 then 2 else (if i<5 then 3 else 2))) else (if i<9 then (if i<7 then 5 else (if i<8 then 2 else 23)) else (if i<10 then 2 else (if i<11 then 3 else 2)))) else (if i<18 then (if i<15 then (if i<13 then 0 else (if i<14 then 2 else 53)) else (if i<16 then 2 else (if i<17 then 3 else 2))) else (if i<21 then (if i<19 then 131 else (if i<20 then 2 else 2371)) else (if i<22 then 2 else (if i<23 then 3 else 2))))) else (if i<36 then (if i<30 then (if i<27 then (if i<25 then 7 else (if i<26 then 2 else 5)) else (if i<28 then 2 else (if i<29 then 3 else 2))) else (if i<33 then (if i<31 then 13 else (if i<32 then 2 else 10091)) else (if i<34 then 2 else (if i<35 then 3 else 2)))) else (if i<42 then (if i<39 then (if i<37 then 5 else (if i<38 then 2 else 7)) else (if i<40 then 2 else (if i<41 then 3 else 2))) else (if i<45 then (if i<43 then 179 else (if i<44 then 2 else 797)) else (if i<46 then 2 else (if i<47 then 3 else 2)))))) else (if i<72 then (if i<60 then (if i<54 then (if i<51 then (if i<49 then 19 else (if i<50 then 2 else 3391)) else (if i<52 then 2 else (if i<53 then 3 else 2))) else (if i<57 then (if i<55 then 23 else (if i<56 then 2 else 5)) else (if i<58 then 2 else (if i<59 then 3 else 2)))) else (if i<66 then (if i<63 then (if i<61 then 11 else (if i<62 then 2 else 130873)) else (if i<64 then 2 else (if i<65 then 3 else 2))) else (if i<69 then (if i<67 then 5 else (if i<68 then 2 else 59)) else (if i<70 then 2 else (if i<71 then 3 else 2))))) else (if i<84 then (if i<78 then (if i<75 then (if i<73 then 17 else (if i<74 then 2 else 83)) else (if i<76 then 2 else (if i<77 then 3 else 2))) else (if i<81 then (if i<79 then 18713 else (if i<80 then 2 else 7)) else (if i<82 then 2 else (if i<83 then 3 else 2)))) else (if i<90 then (if i<87 then (if i<85 then 61 else (if i<86 then 2 else 5)) else (if i<88 then 2 else (if i<89 then 3 else 2))) else (if i<93 then (if i<91 then 41 else (if i<92 then 2 else 29)) else (if i<94 then 2 else (if i<95 then 3 else 2))))))) else (if i<144 then (if i<120 then (if i<108 then (if i<102 then (if i<99 then (if i<97 then 5 else (if i<98 then 2 else 1873)) else (if i<100 then 2 else (if i<101 then 3 else 2))) else (if i<105 then (if i<103 then 67 else (if i<104 then 2 else 11)) else (if i<106 then 2 else (if i<107 then 3 else 2)))) else (if i<114 then (if i<111 then (if i<109 then 7 else (if i<110 then 2 else 37)) else (if i<112 then 2 else (if i<113 then 3 else 2))) else (if i<117 then (if i<115 then 643 else (if i<116 then 2 else 5)) else (if i<118 then 2 else (if i<119 then 3 else 2))))) else (if i<132 then (if i<126 then (if i<123 then (if i<121 then 53 else (if i<122 then 2 else 7)) else (if i<124 then 2 else (if i<125 then 3 else 2))) else (if i<129 then (if i<127 then 5 else (if i<128 then 2 else 2503)) else (if i<130 then 2 else (if i<131 then 3 else 2)))) else (if i<138 then (if i<135 then (if i<133 then 0 else (if i<134 then 2 else 13)) else (if i<136 then 2 else (if i<137 then 3 else 2))) else (if i<141 then (if i<139 then 2053 else (if i<140 then 2 else 17)) else (if i<142 then 2 else (if i<143 then 3 else 2)))))) else (if i<168 then (if i<156 then (if i<150 then (if i<147 then (if i<145 then 0 else (if i<146 then 2 else 5)) else (if i<148 then 2 else (if i<149 then 3 else 2))) else (if i<153 then (if i<151 then 7 else (if i<152 then 2 else 89)) else (if i<154 then 2 else (if i<155 then 3 else 2)))) else (if i<162 then (if i<159 then (if i<157 then 5 else (if i<158 then 2 else 31)) else (if i<160 then 2 else (if i<161 then 3 else 2))) else (if i<165 then (if i<163 then 19 else (if i<164 then 2 else 7)) else (if i<166 then 2 else (if i<167 then 3 else 2))))) else (if i<180 then (if i<174 then (if i<171 then (if i<169 then 0 else (if i<170 then 2 else 11)) else (if i<172 then 2 else (if i<173 then 3 else 2))) else (if i<177 then (if i<175 then 17 else (if i<176 then 2 else 5)) else (if i<178 then 2 else (if i<179 then 3 else 2)))) else (if i<186 then (if i<183 then (if i<181 then 53597 else (if i<182 then 2 else 181)) else (if i<184 then 2 else (if i<185 then 3 else 2))) else (if i<189 then (if i<187 then 5 else (if i<188 then 2 else 9791)) else (if i<190 then 2 else (if i<191 then 3 else 2)))))))) else (if i<288 then (if i<240 then (if i<216 then (if i<204 then (if i<198 then (if i<195 then (if i<193 then 7 else (if i<194 then 2 else 103)) else (if i<196 then 2 else (if i<197 then 3 else 2))) else (if i<201 then (if i<199 then 320317 else (if i<200 then 2 else 19)) else (if i<202 then 2 else (if i<203 then 3 else 2)))) else (if i<210 then (if i<207 then (if i<205 then 293 else (if i<206 then 2 else 5)) else (if i<208 then 2 else (if i<209 then 3 else 2))) else (if i<213 then (if i<211 then 12517 else (if i<212 then 2 else 13)) else (if i<214 then 2 else (if i<215 then 3 else 2))))) else (if i<228 then (if i<222 then (if i<219 then (if i<217 then 5 else (if i<218 then 2 else 71)) else (if i<220 then 2 else (if i<221 then 3 else 2))) else (if i<225 then (if i<223 then 33203 else (if i<224 then 2 else 157)) else (if i<226 then 2 else (if i<227 then 3 else 2)))) else (if i<234 then (if i<231 then (if i<229 then 0 else (if i<230 then 2 else 62507)) else (if i<232 then 2 else (if i<233 then 3 else 2))) else (if i<237 then (if i<235 then 7 else (if i<236 then 2 else 5)) else (if i<238 then 2 else (if i<239 then 3 else 2)))))) else (if i<264 then (if i<252 then (if i<246 then (if i<243 then (if i<241 then 83 else (if i<242 then 2 else 17)) else (if i<244 then 2 else (if i<245 then 3 else 2))) else (if i<249 then (if i<247 then 5 else (if i<248 then 2 else 7)) else (if i<250 then 2 else (if i<251 then 3 else 2)))) else (if i<258 then (if i<255 then (if i<253 then 521 else (if i<254 then 2 else 41)) else (if i<256 then 2 else (if i<257 then 3 else 2))) else (if i<261 then (if i<259 then 11 else (if i<260 then 2 else 43)) else (if i<262 then 2 else (if i<263 then 3 else 2))))) else (if i<276 then (if i<270 then (if i<267 then (if i<265 then 13 else (if i<266 then 2 else 5)) else (if i<268 then 2 else (if i<269 then 3 else 2))) else (if i<273 then (if i<271 then 20693 else (if i<272 then 2 else 211)) else (if i<274 then 2 else (if i<275 then 3 else 2)))) else (if i<282 then (if i<279 then (if i<277 then 5 else (if i<278 then 2 else 267611)) else (if i<280 then 2 else (if i<281 then 3 else 2))) else (if i<285 then (if i<283 then 31 else (if i<284 then 2 else 23)) else (if i<286 then 2 else (if i<287 then 3 else 2))))))) else (if i<336 then (if i<312 then (if i<300 then (if i<294 then (if i<291 then (if i<289 then 0 else (if i<290 then 2 else 7)) else (if i<292 then 2 else (if i<293 then 3 else 2))) else (if i<297 then (if i<295 then 353 else (if i<296 then 2 else 5)) else (if i<298 then 2 else (if i<299 then 3 else 2)))) else (if i<306 then (if i<303 then (if i<301 then 0 else (if i<302 then 2 else 11)) else (if i<304 then 2 else (if i<305 then 3 else 2))) else (if i<309 then (if i<307 then 5 else (if i<308 then 2 else 127)) else (if i<310 then 2 else (if i<311 then 3 else 2))))) else (if i<324 then (if i<318 then (if i<315 then (if i<313 then 0 else (if i<314 then 2 else 19)) else (if i<316 then 2 else (if i<317 then 3 else 2))) else (if i<321 then (if i<319 then 7 else (if i<320 then 2 else 281)) else (if i<322 then 2 else (if i<323 then 3 else 2)))) else (if i<330 then (if i<327 then (if i<325 then 11 else (if i<326 then 2 else 5)) else (if i<328 then 2 else (if i<329 then 3 else 2))) else (if i<333 then (if i<331 then 23 else (if i<332 then 2 else 7)) else (if i<334 then 2 else (if i<335 then 3 else 2)))))) else (if i<360 then (if i<348 then (if i<342 then (if i<339 then (if i<337 then 5 else (if i<338 then 2 else 31481)) else (if i<340 then 2 else (if i<341 then 3 else 2))) else (if i<345 then (if i<343 then 13 else (if i<344 then 2 else 17)) else (if i<346 then 2 else (if i<347 then 3 else 2)))) else (if i<354 then (if i<351 then (if i<349 then 137 else (if i<350 then 2 else 38693)) else (if i<352 then 2 else (if i<353 then 3 else 2))) else (if i<357 then (if i<355 then 263 else (if i<356 then 2 else 5)) else (if i<358 then 2 else (if i<359 then 3 else 2))))) else (if i<372 then (if i<366 then (if i<363 then (if i<361 then 7 else (if i<362 then 2 else 149)) else (if i<364 then 2 else (if i<365 then 3 else 2))) else (if i<369 then (if i<367 then 5 else (if i<368 then 2 else 11)) else (if i<370 then 2 else (if i<371 then 3 else 2)))) else (if i<378 then (if i<375 then (if i<373 then 0 else (if i<374 then 2 else 7)) else (if i<376 then 2 else (if i<377 then 3 else 2))) else (if i<381 then (if i<379 then 17 else (if i<380 then 2 else 14221)) else (if i<383 then (if i<382 then 2 else 3) else (if i<384 then 2 else 0)))))))))
def covers (i : ℕ) : Bool := decide (137602096979+i ∈ primes) || (decide (2≤divisor i) && decide (divisor i<137602096979+i) && decide ((137602096979+i)%(divisor i)=0))
theorem segment : (List.range 385).all covers=true := by decide +kernel
theorem all_primes {p : ℕ} (h : p.Prime) (ha : 137602096979≤p) (hb : p≤137602097363) : p∈primes := by
  have hh := List.all_eq_true.mp segment (p-137602096979) (List.mem_range.mpr (by omega))
  simp only [covers,show 137602096979+(p-137602096979)=p by omega,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases hh with hmem | ⟨⟨hlo,hhi⟩,hd⟩
  · exact hmem
  · rcases h.eq_one_or_self_of_dvd _ (Nat.dvd_iff_mod_eq_zero.mpr hd) with e|e <;> omega
theorem ranked : ∃ n : ℕ, 0<n ∧ (∀ i≤10, 137602096979≤Nat.nth Nat.Prime (n+i-1) ∧ Nat.nth Nat.Prime (n+i-1)≤137602097363) ∧
    (∀ i≤10, ∀ j≤10, Squarefree (Nat.nth Nat.Prime (n+i-1)+Nat.nth Nat.Prime (n+j-1))) := by
  have bounds : primes.all (fun p => decide (137602096979≤p ∧ p≤137602097363))=true := by decide +kernel
  have subset : primes.toFinset ⊆ (Finset.Icc 137602096979 137602097363).filter Nat.Prime := by
    intro p hp
    have mem := List.mem_toFinset.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (of_decide_eq_true (List.all_eq_true.mp bounds p mem)),members_prime p mem⟩
  have card : 11 ≤ primes.toFinset.card := by decide +kernel
  obtain ⟨n,hn,hr,_⟩ := OMA.RankedPrimeWindow.consecutive_primes_of_card (m:=10) (card.trans (Finset.card_le_card subset))
  refine ⟨n,hn,hr,?_⟩
  intro i hi j hj
  exact good (all_primes (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _) (hr i hi).1 (hr i hi).2) (all_primes (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _) (hr j hj).1 (hr j hj).2)
#print axioms ranked
end OMA.WindowEleven
