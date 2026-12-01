import PrimeWindowCert
import RankedPrimeWindow
namespace OMA.WindowTen
open OMA.PrimeWindowCert
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem certified2 : Nat.Prime 2 := by decide +kernel
theorem certified3 : Nat.Prime 3 := by decide +kernel
theorem certified5 : Nat.Prime 5 := by decide +kernel
theorem certified7 : Nat.Prime 7 := by decide +kernel
theorem certified11 : Nat.Prime 11 := by decide +kernel
theorem certified13 : Nat.Prime 13 := by decide +kernel
theorem certified17 : Nat.Prime 17 := by decide +kernel
theorem certified19 : Nat.Prime 19 := by decide +kernel
theorem certified23 : Nat.Prime 23 := by decide +kernel
theorem certified29 : Nat.Prime 29 := by decide +kernel
theorem certified31 : Nat.Prime 31 := by decide +kernel
theorem certified37 : Nat.Prime 37 := by decide +kernel
theorem certified41 : Nat.Prime 41 := by decide +kernel
theorem certified43 : Nat.Prime 43 := by decide +kernel
theorem certified47 : Nat.Prime 47 := by decide +kernel
theorem certified53 : Nat.Prime 53 := by decide +kernel
theorem certified61 : Nat.Prime 61 := by decide +kernel
theorem certified67 : Nat.Prime 67 := by decide +kernel
theorem certified71 : Nat.Prime 71 := by decide +kernel
theorem certified89 : Nat.Prime 89 := by decide +kernel
theorem certified97 : Nat.Prime 97 := by decide +kernel
theorem certified107 : Nat.Prime 107 := by decide +kernel
theorem certified179 : Nat.Prime 179 := prime_from_table 179 2 8 (by decide) (by decide) [2,89] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified89) (by decide +kernel) (by decide +kernel)
theorem certified251 : Nat.Prime 251 := prime_from_table 251 6 8 (by decide) (by decide) [2,5,5,5] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified5
    · exact certified5) (by decide +kernel) (by decide +kernel)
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
theorem certified271 : Nat.Prime 271 := prime_from_table 271 6 9 (by decide) (by decide) [2,3,3,3,5] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified5) (by decide +kernel) (by decide +kernel)
theorem certified373 : Nat.Prime 373 := prime_from_table 373 2 9 (by decide) (by decide) [2,2,3,31] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified31) (by decide +kernel) (by decide +kernel)
theorem certified449 : Nat.Prime 449 := prime_from_table 449 3 9 (by decide) (by decide) [2,2,2,2,2,2,7] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified7) (by decide +kernel) (by decide +kernel)
theorem certified463 : Nat.Prime 463 := prime_from_table 463 3 9 (by decide) (by decide) [2,3,7,11] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified7
    · exact certified11) (by decide +kernel) (by decide +kernel)
theorem certified83 : Nat.Prime 83 := by decide +kernel
theorem certified499 : Nat.Prime 499 := prime_from_table 499 7 9 (by decide) (by decide) [2,3,83] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified83) (by decide +kernel) (by decide +kernel)
theorem certified617 : Nat.Prime 617 := prime_from_table 617 3 10 (by decide) (by decide) [2,2,2,7,11] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified7
    · exact certified11) (by decide +kernel) (by decide +kernel)
theorem certified677 : Nat.Prime 677 := prime_from_table 677 2 10 (by decide) (by decide) [2,2,13,13] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified13
    · exact certified13) (by decide +kernel) (by decide +kernel)
theorem certified683 : Nat.Prime 683 := prime_from_table 683 5 10 (by decide) (by decide) [2,11,31] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified11
    · exact certified31) (by decide +kernel) (by decide +kernel)
theorem certified761 : Nat.Prime 761 := prime_from_table 761 6 10 (by decide) (by decide) [2,2,2,5,19] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified19) (by decide +kernel) (by decide +kernel)
theorem certified977 : Nat.Prime 977 := prime_from_table 977 3 10 (by decide) (by decide) [2,2,2,2,61] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified61) (by decide +kernel) (by decide +kernel)
theorem certified491 : Nat.Prime 491 := prime_from_table 491 2 9 (by decide) (by decide) [2,5,7,7] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified7
    · exact certified7) (by decide +kernel) (by decide +kernel)
theorem certified983 : Nat.Prime 983 := prime_from_table 983 5 10 (by decide) (by decide) [2,491] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified491) (by decide +kernel) (by decide +kernel)
theorem certified1051 : Nat.Prime 1051 := prime_from_table 1051 7 11 (by decide) (by decide) [2,3,5,5,7] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified5
    · exact certified7) (by decide +kernel) (by decide +kernel)
theorem certified1289 : Nat.Prime 1289 := prime_from_table 1289 6 11 (by decide) (by decide) [2,2,2,7,23] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified7
    · exact certified23) (by decide +kernel) (by decide +kernel)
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
theorem certified181 : Nat.Prime 181 := prime_from_table 181 2 8 (by decide) (by decide) [2,2,3,3,5] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified5) (by decide +kernel) (by decide +kernel)
theorem certified1811 : Nat.Prime 1811 := prime_from_table 1811 6 11 (by decide) (by decide) [2,5,181] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified181) (by decide +kernel) (by decide +kernel)
theorem certified3623 : Nat.Prime 3623 := prime_from_table 3623 5 12 (by decide) (by decide) [2,1811] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified1811) (by decide +kernel) (by decide +kernel)
theorem certified4093 : Nat.Prime 4093 := prime_from_table 4093 2 12 (by decide) (by decide) [2,2,3,11,31] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified11
    · exact certified31) (by decide +kernel) (by decide +kernel)
theorem certified331 : Nat.Prime 331 := prime_from_table 331 3 9 (by decide) (by decide) [2,3,5,11] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified11) (by decide +kernel) (by decide +kernel)
theorem certified5297 : Nat.Prime 5297 := prime_from_table 5297 3 13 (by decide) (by decide) [2,2,2,2,331] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified331) (by decide +kernel) (by decide +kernel)
theorem certified941 : Nat.Prime 941 := prime_from_table 941 2 10 (by decide) (by decide) [2,2,5,47] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified47) (by decide +kernel) (by decide +kernel)
theorem certified5647 : Nat.Prime 5647 := prime_from_table 5647 3 13 (by decide) (by decide) [2,3,941] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified941) (by decide +kernel) (by decide +kernel)
theorem certified6007 : Nat.Prime 6007 := prime_from_table 6007 3 13 (by decide) (by decide) [2,3,7,11,13] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified7
    · exact certified11
    · exact certified13) (by decide +kernel) (by decide +kernel)
theorem certified487 : Nat.Prime 487 := prime_from_table 487 3 9 (by decide) (by decide) [2,3,3,3,3,3] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified3) (by decide +kernel) (by decide +kernel)
theorem certified7793 : Nat.Prime 7793 := prime_from_table 7793 3 13 (by decide) (by decide) [2,2,2,2,487] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified487) (by decide +kernel) (by decide +kernel)
theorem certified4271 : Nat.Prime 4271 := prime_from_table 4271 7 13 (by decide) (by decide) [2,5,7,61] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified7
    · exact certified61) (by decide +kernel) (by decide +kernel)
theorem certified8543 : Nat.Prime 8543 := prime_from_table 8543 5 14 (by decide) (by decide) [2,4271] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified4271) (by decide +kernel) (by decide +kernel)
theorem certified269 : Nat.Prime 269 := prime_from_table 269 2 9 (by decide) (by decide) [2,2,67] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified67) (by decide +kernel) (by decide +kernel)
theorem certified8609 : Nat.Prime 8609 := prime_from_table 8609 3 14 (by decide) (by decide) [2,2,2,2,2,269] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified269) (by decide +kernel) (by decide +kernel)
theorem certified313 : Nat.Prime 313 := prime_from_table 313 10 9 (by decide) (by decide) [2,2,2,3,13] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified13) (by decide +kernel) (by decide +kernel)
theorem certified9391 : Nat.Prime 9391 := prime_from_table 9391 3 14 (by decide) (by decide) [2,3,5,313] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified313) (by decide +kernel) (by decide +kernel)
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
theorem certified881 : Nat.Prime 881 := prime_from_table 881 3 10 (by decide) (by decide) [2,2,2,2,5,11] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified11) (by decide +kernel) (by decide +kernel)
theorem certified15859 : Nat.Prime 15859 := prime_from_table 15859 2 14 (by decide) (by decide) [2,3,3,881] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified881) (by decide +kernel) (by decide +kernel)
theorem certified3083 : Nat.Prime 3083 := prime_from_table 3083 2 12 (by decide) (by decide) [2,23,67] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified23
    · exact certified67) (by decide +kernel) (by decide +kernel)
theorem certified36997 : Nat.Prime 36997 := prime_from_table 36997 2 16 (by decide) (by decide) [2,2,3,3083] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3083) (by decide +kernel) (by decide +kernel)
theorem certified38281 : Nat.Prime 38281 := prime_from_table 38281 14 16 (by decide) (by decide) [2,2,2,3,5,11,29] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified11
    · exact certified29) (by decide +kernel) (by decide +kernel)
theorem certified757 : Nat.Prime 757 := prime_from_table 757 2 10 (by decide) (by decide) [2,2,3,3,3,7] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified7) (by decide +kernel) (by decide +kernel)
theorem certified48449 : Nat.Prime 48449 := prime_from_table 48449 3 16 (by decide) (by decide) [2,2,2,2,2,2,757] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified757) (by decide +kernel) (by decide +kernel)
theorem certified191 : Nat.Prime 191 := prime_from_table 191 19 8 (by decide) (by decide) [2,5,19] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified19) (by decide +kernel) (by decide +kernel)
theorem certified19483 : Nat.Prime 19483 := prime_from_table 19483 2 15 (by decide) (by decide) [2,3,17,191] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified17
    · exact certified191) (by decide +kernel) (by decide +kernel)
theorem certified77933 : Nat.Prime 77933 := prime_from_table 77933 2 17 (by decide) (by decide) [2,2,19483] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified19483) (by decide +kernel) (by decide +kernel)
theorem certified78017 : Nat.Prime 78017 := prime_from_table 78017 3 17 (by decide) (by decide) [2,2,2,2,2,2,23,53] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified23
    · exact certified53) (by decide +kernel) (by decide +kernel)
theorem certified2647 : Nat.Prime 2647 := prime_from_table 2647 3 12 (by decide) (by decide) [2,3,3,3,7,7] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified7
    · exact certified7) (by decide +kernel) (by decide +kernel)
theorem certified79411 : Nat.Prime 79411 := prime_from_table 79411 2 17 (by decide) (by decide) [2,3,5,2647] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified2647) (by decide +kernel) (by decide +kernel)
theorem certified419 : Nat.Prime 419 := prime_from_table 419 2 9 (by decide) (by decide) [2,11,19] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified11
    · exact certified19) (by decide +kernel) (by decide +kernel)
theorem certified839 : Nat.Prime 839 := prime_from_table 839 11 10 (by decide) (by decide) [2,419] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified419) (by decide +kernel) (by decide +kernel)
theorem certified31883 : Nat.Prime 31883 := prime_from_table 31883 2 15 (by decide) (by decide) [2,19,839] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified19
    · exact certified839) (by decide +kernel) (by decide +kernel)
theorem certified191299 : Nat.Prime 191299 := prime_from_table 191299 3 18 (by decide) (by decide) [2,3,31883] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified31883) (by decide +kernel) (by decide +kernel)
theorem certified1879 : Nat.Prime 1879 := prime_from_table 1879 6 11 (by decide) (by decide) [2,3,313] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified313) (by decide +kernel) (by decide +kernel)
theorem certified270577 : Nat.Prime 270577 := prime_from_table 270577 7 19 (by decide) (by decide) [2,2,2,2,3,3,1879] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified1879) (by decide +kernel) (by decide +kernel)
theorem certified53951 : Nat.Prime 53951 := prime_from_table 53951 7 16 (by decide) (by decide) [2,5,5,13,83] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified5
    · exact certified13
    · exact certified83) (by decide +kernel) (by decide +kernel)
theorem certified323707 : Nat.Prime 323707 := prime_from_table 323707 2 19 (by decide) (by decide) [2,3,53951] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified53951) (by decide +kernel) (by decide +kernel)
theorem certified137 : Nat.Prime 137 := prime_from_table 137 3 8 (by decide) (by decide) [2,2,2,17] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified17) (by decide +kernel) (by decide +kernel)
theorem certified823 : Nat.Prime 823 := prime_from_table 823 3 10 (by decide) (by decide) [2,3,137] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified137) (by decide +kernel) (by decide +kernel)
theorem certified408209 : Nat.Prime 408209 := prime_from_table 408209 3 19 (by decide) (by decide) [2,2,2,2,31,823] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified31
    · exact certified823) (by decide +kernel) (by decide +kernel)
theorem certified6551 : Nat.Prime 6551 := prime_from_table 6551 17 13 (by decide) (by decide) [2,5,5,131] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified5
    · exact certified131) (by decide +kernel) (by decide +kernel)
theorem certified471673 : Nat.Prime 471673 := prime_from_table 471673 13 19 (by decide) (by decide) [2,2,2,3,3,6551] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified6551) (by decide +kernel) (by decide +kernel)
theorem certified13921 : Nat.Prime 13921 := prime_from_table 13921 7 14 (by decide) (by decide) [2,2,2,2,2,3,5,29] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified29) (by decide +kernel) (by decide +kernel)
theorem certified807419 : Nat.Prime 807419 := prime_from_table 807419 2 20 (by decide) (by decide) [2,29,13921] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified29
    · exact certified13921) (by decide +kernel) (by decide +kernel)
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
theorem certified167711 : Nat.Prime 167711 := prime_from_table 167711 11 18 (by decide) (by decide) [2,5,31,541] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified31
    · exact certified541) (by decide +kernel) (by decide +kernel)
theorem certified1006267 : Nat.Prime 1006267 := prime_from_table 1006267 2 20 (by decide) (by decide) [2,3,167711] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified167711) (by decide +kernel) (by decide +kernel)
theorem certified1463617 : Nat.Prime 1463617 := prime_from_table 1463617 10 21 (by decide) (by decide) [2,2,2,2,2,2,3,3,3,7,11,11] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified7
    · exact certified11
    · exact certified11) (by decide +kernel) (by decide +kernel)
theorem certified379 : Nat.Prime 379 := prime_from_table 379 2 9 (by decide) (by decide) [2,3,3,3,7] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified7) (by decide +kernel) (by decide +kernel)
theorem certified2030683 : Nat.Prime 2030683 := prime_from_table 2030683 3 21 (by decide) (by decide) [2,3,19,47,379] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified19
    · exact certified47
    · exact certified379) (by decide +kernel) (by decide +kernel)
theorem certified733 : Nat.Prime 733 := prime_from_table 733 6 10 (by decide) (by decide) [2,2,3,61] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified61) (by decide +kernel) (by decide +kernel)
theorem certified1973 : Nat.Prime 1973 := prime_from_table 1973 2 11 (by decide) (by decide) [2,2,17,29] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified17
    · exact certified29) (by decide +kernel) (by decide +kernel)
theorem certified2892419 : Nat.Prime 2892419 := prime_from_table 2892419 2 22 (by decide) (by decide) [2,733,1973] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified733
    · exact certified1973) (by decide +kernel) (by decide +kernel)
theorem certified5261 : Nat.Prime 5261 := prime_from_table 5261 2 13 (by decide) (by decide) [2,2,5,263] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified263) (by decide +kernel) (by decide +kernel)
theorem certified6565729 : Nat.Prime 6565729 := prime_from_table 6565729 17 23 (by decide) (by decide) [2,2,2,2,2,3,13,5261] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified13
    · exact certified5261) (by decide +kernel) (by decide +kernel)
theorem certified101 : Nat.Prime 101 := by decide +kernel
theorem certified5051 : Nat.Prime 5051 := prime_from_table 5051 2 13 (by decide) (by decide) [2,5,5,101] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified5
    · exact certified101) (by decide +kernel) (by decide +kernel)
theorem certified10103 : Nat.Prime 10103 := prime_from_table 10103 5 14 (by decide) (by decide) [2,5051] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified5051) (by decide +kernel) (by decide +kernel)
theorem certified10446503 : Nat.Prime 10446503 := prime_from_table 10446503 5 24 (by decide) (by decide) [2,11,47,10103] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified11
    · exact certified47
    · exact certified10103) (by decide +kernel) (by decide +kernel)
theorem certified59 : Nat.Prime 59 := by decide +kernel
theorem certified6491 : Nat.Prime 6491 := prime_from_table 6491 2 13 (by decide) (by decide) [2,5,11,59] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified11
    · exact certified59) (by decide +kernel) (by decide +kernel)
theorem certified12983 : Nat.Prime 12983 := prime_from_table 12983 5 14 (by decide) (by decide) [2,6491] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified6491) (by decide +kernel) (by decide +kernel)
theorem certified77899 : Nat.Prime 77899 := prime_from_table 77899 14 17 (by decide) (by decide) [2,3,12983] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified12983) (by decide +kernel) (by decide +kernel)
theorem certified1869577 : Nat.Prime 1869577 := prime_from_table 1869577 7 21 (by decide) (by decide) [2,2,2,3,77899] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified77899) (by decide +kernel) (by decide +kernel)
theorem certified11217463 : Nat.Prime 11217463 := prime_from_table 11217463 3 24 (by decide) (by decide) [2,3,1869577] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified1869577) (by decide +kernel) (by decide +kernel)
theorem certified8837 : Nat.Prime 8837 := prime_from_table 8837 2 14 (by decide) (by decide) [2,2,47,47] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified47
    · exact certified47) (by decide +kernel) (by decide +kernel)
theorem certified706961 : Nat.Prime 706961 := prime_from_table 706961 3 20 (by decide) (by decide) [2,2,2,2,5,8837] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified8837) (by decide +kernel) (by decide +kernel)
theorem certified14139221 : Nat.Prime 14139221 := prime_from_table 14139221 2 24 (by decide) (by decide) [2,2,5,706961] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified706961) (by decide +kernel) (by decide +kernel)
theorem certified7001 : Nat.Prime 7001 := prime_from_table 7001 3 13 (by decide) (by decide) [2,2,2,5,5,5,7] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified5
    · exact certified5
    · exact certified7) (by decide +kernel) (by decide +kernel)
theorem certified16256323 : Nat.Prime 16256323 := prime_from_table 16256323 2 24 (by decide) (by decide) [2,3,3,3,43,7001] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified43
    · exact certified7001) (by decide +kernel) (by decide +kernel)
theorem certified911 : Nat.Prime 911 := prime_from_table 911 17 10 (by decide) (by decide) [2,5,7,13] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified7
    · exact certified13) (by decide +kernel) (by decide +kernel)
theorem certified239 : Nat.Prime 239 := prime_from_table 239 7 8 (by decide) (by decide) [2,7,17] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified7
    · exact certified17) (by decide +kernel) (by decide +kernel)
theorem certified16982863 : Nat.Prime 16982863 := prime_from_table 16982863 3 25 (by decide) (by decide) [2,3,13,239,911] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified13
    · exact certified239
    · exact certified911) (by decide +kernel) (by decide +kernel)
theorem certified859 : Nat.Prime 859 := prime_from_table 859 2 10 (by decide) (by decide) [2,3,11,13] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified11
    · exact certified13) (by decide +kernel) (by decide +kernel)
theorem certified383 : Nat.Prime 383 := prime_from_table 383 5 9 (by decide) (by decide) [2,191] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified191) (by decide +kernel) (by decide +kernel)
theorem certified18423833 : Nat.Prime 18423833 := prime_from_table 18423833 5 25 (by decide) (by decide) [2,2,2,7,383,859] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified7
    · exact certified383
    · exact certified859) (by decide +kernel) (by decide +kernel)
theorem certified443 : Nat.Prime 443 := prime_from_table 443 2 9 (by decide) (by decide) [2,13,17] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified13
    · exact certified17) (by decide +kernel) (by decide +kernel)
theorem certified1933 : Nat.Prime 1933 := prime_from_table 1933 5 11 (by decide) (by decide) [2,2,3,7,23] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified7
    · exact certified23) (by decide +kernel) (by decide +kernel)
theorem certified42815951 : Nat.Prime 42815951 := prime_from_table 42815951 17 26 (by decide) (by decide) [2,5,5,443,1933] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified5
    · exact certified443
    · exact certified1933) (by decide +kernel) (by decide +kernel)
theorem certified103 : Nat.Prime 103 := by decide +kernel
theorem certified1237 : Nat.Prime 1237 := prime_from_table 1237 2 11 (by decide) (by decide) [2,2,3,103] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified103) (by decide +kernel) (by decide +kernel)
theorem certified44056993 : Nat.Prime 44056993 := prime_from_table 44056993 11 26 (by decide) (by decide) [2,2,2,2,2,3,7,53,1237] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified7
    · exact certified53
    · exact certified1237) (by decide +kernel) (by decide +kernel)
theorem certified307 : Nat.Prime 307 := prime_from_table 307 5 9 (by decide) (by decide) [2,3,3,17] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified17) (by decide +kernel) (by decide +kernel)
theorem certified1229 : Nat.Prime 1229 := prime_from_table 1229 2 11 (by decide) (by decide) [2,2,307] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified307) (by decide +kernel) (by decide +kernel)
theorem certified2459 : Nat.Prime 2459 := prime_from_table 2459 2 12 (by decide) (by decide) [2,1229] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified1229) (by decide +kernel) (by decide +kernel)
theorem certified167213 : Nat.Prime 167213 := prime_from_table 167213 2 18 (by decide) (by decide) [2,2,17,2459] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified17
    · exact certified2459) (by decide +kernel) (by decide +kernel)
theorem certified202662157 : Nat.Prime 202662157 := prime_from_table 202662157 7 28 (by decide) (by decide) [2,2,3,101,167213] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified101
    · exact certified167213) (by decide +kernel) (by decide +kernel)
theorem certified743 : Nat.Prime 743 := prime_from_table 743 5 10 (by decide) (by decide) [2,7,53] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified7
    · exact certified53) (by decide +kernel) (by decide +kernel)
theorem certified434276071 : Nat.Prime 434276071 := prime_from_table 434276071 6 29 (by decide) (by decide) [2,3,5,743,19483] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified743
    · exact certified19483) (by decide +kernel) (by decide +kernel)
theorem certified24126449 : Nat.Prime 24126449 := prime_from_table 24126449 3 25 (by decide) (by decide) [2,2,2,2,23,53,1237] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified23
    · exact certified53
    · exact certified1237) (by decide +kernel) (by decide +kernel)
theorem certified434276083 : Nat.Prime 434276083 := prime_from_table 434276083 2 29 (by decide) (by decide) [2,3,3,24126449] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified24126449) (by decide +kernel) (by decide +kernel)
theorem certified3041 : Nat.Prime 3041 := prime_from_table 3041 3 12 (by decide) (by decide) [2,2,2,2,2,5,19] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified19) (by decide +kernel) (by decide +kernel)
theorem certified1082597 : Nat.Prime 1082597 := prime_from_table 1082597 2 21 (by decide) (by decide) [2,2,89,3041] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified89
    · exact certified3041) (by decide +kernel) (by decide +kernel)
theorem certified253327699 : Nat.Prime 253327699 := prime_from_table 253327699 2 28 (by decide) (by decide) [2,3,3,13,1082597] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified13
    · exact certified1082597) (by decide +kernel) (by decide +kernel)
theorem certified1013310797 : Nat.Prime 1013310797 := prime_from_table 1013310797 2 30 (by decide) (by decide) [2,2,253327699] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified253327699) (by decide +kernel) (by decide +kernel)
theorem certified1171 : Nat.Prime 1171 := prime_from_table 1171 2 11 (by decide) (by decide) [2,3,3,5,13] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified5
    · exact certified13) (by decide +kernel) (by decide +kernel)
theorem certified144223 : Nat.Prime 144223 := prime_from_table 144223 3 18 (by decide) (by decide) [2,3,13,43,43] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified13
    · exact certified43
    · exact certified43) (by decide +kernel) (by decide +kernel)
theorem certified1013310799 : Nat.Prime 1013310799 := prime_from_table 1013310799 13 30 (by decide) (by decide) [2,3,1171,144223] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified1171
    · exact certified144223) (by decide +kernel) (by decide +kernel)
theorem certified1485793 : Nat.Prime 1485793 := prime_from_table 1485793 17 21 (by decide) (by decide) [2,2,2,2,2,3,3,7,11,67] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified7
    · exact certified11
    · exact certified67) (by decide +kernel) (by decide +kernel)
theorem certified1013310827 : Nat.Prime 1013310827 := prime_from_table 1013310827 2 30 (by decide) (by decide) [2,11,31,1485793] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified11
    · exact certified31
    · exact certified1485793) (by decide +kernel) (by decide +kernel)
theorem certified28147523 : Nat.Prime 28147523 := prime_from_table 28147523 2 25 (by decide) (by decide) [2,13,1082597] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified13
    · exact certified1082597) (by decide +kernel) (by decide +kernel)
theorem certified1013310829 : Nat.Prime 1013310829 := prime_from_table 1013310829 7 30 (by decide) (by decide) [2,2,3,3,28147523] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified28147523) (by decide +kernel) (by decide +kernel)
theorem certified8419 : Nat.Prime 8419 := prime_from_table 8419 3 14 (by decide) (by decide) [2,3,23,61] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified23
    · exact certified61) (by decide +kernel) (by decide +kernel)
theorem certified1013310841 : Nat.Prime 1013310841 := prime_from_table 1013310841 19 30 (by decide) (by decide) [2,2,2,3,5,17,59,8419] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified17
    · exact certified59
    · exact certified8419) (by decide +kernel) (by decide +kernel)
theorem certified39301 : Nat.Prime 39301 := prime_from_table 39301 7 16 (by decide) (by decide) [2,2,3,5,5,131] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified5
    · exact certified131) (by decide +kernel) (by decide +kernel)
theorem certified3039932351 : Nat.Prime 3039932351 := prime_from_table 3039932351 7 32 (by decide) (by decide) [2,5,5,7,13,17,39301] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified5
    · exact certified5
    · exact certified7
    · exact certified13
    · exact certified17
    · exact certified39301) (by decide +kernel) (by decide +kernel)
theorem certified199 : Nat.Prime 199 := prime_from_table 199 3 8 (by decide) (by decide) [2,3,3,11] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified11) (by decide +kernel) (by decide +kernel)
theorem certified22937 : Nat.Prime 22937 := prime_from_table 22937 3 15 (by decide) (by decide) [2,2,2,47,61] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified47
    · exact certified61) (by decide +kernel) (by decide +kernel)
theorem certified3039932359 : Nat.Prime 3039932359 := prime_from_table 3039932359 6 32 (by decide) (by decide) [2,3,3,37,199,22937] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified37
    · exact certified199
    · exact certified22937) (by decide +kernel) (by decide +kernel)
theorem certified3581 : Nat.Prime 3581 := prime_from_table 3581 2 12 (by decide) (by decide) [2,2,5,179] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified179) (by decide +kernel) (by decide +kernel)
theorem certified9871 : Nat.Prime 9871 := prime_from_table 9871 3 14 (by decide) (by decide) [2,3,5,7,47] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified7
    · exact certified47) (by decide +kernel) (by decide +kernel)
theorem certified3039932387 : Nat.Prime 3039932387 := prime_from_table 3039932387 2 32 (by decide) (by decide) [2,43,3581,9871] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified43
    · exact certified3581
    · exact certified9871) (by decide +kernel) (by decide +kernel)
theorem certified73 : Nat.Prime 73 := by decide +kernel
theorem certified17137 : Nat.Prime 17137 := prime_from_table 17137 5 15 (by decide) (by decide) [2,2,2,2,3,3,7,17] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified7
    · exact certified17) (by decide +kernel) (by decide +kernel)
theorem certified3039932431 : Nat.Prime 3039932431 := prime_from_table 3039932431 14 32 (by decide) (by decide) [2,3,3,3,3,3,5,73,17137] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified3
    · exact certified5
    · exact certified73
    · exact certified17137) (by decide +kernel) (by decide +kernel)
theorem certified378101 : Nat.Prime 378101 := prime_from_table 378101 2 19 (by decide) (by decide) [2,2,5,5,19,199] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified5
    · exact certified19
    · exact certified199) (by decide +kernel) (by decide +kernel)
theorem certified7562021 : Nat.Prime 7562021 := prime_from_table 7562021 2 23 (by decide) (by decide) [2,2,5,378101] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified378101) (by decide +kernel) (by decide +kernel)
theorem certified3039932443 : Nat.Prime 3039932443 := prime_from_table 3039932443 2 32 (by decide) (by decide) [2,3,67,7562021] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified67
    · exact certified7562021) (by decide +kernel) (by decide +kernel)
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
theorem certified79 : Nat.Prime 79 := by decide +kernel
theorem certified317 : Nat.Prime 317 := prime_from_table 317 2 9 (by decide) (by decide) [2,2,79] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified79) (by decide +kernel) (by decide +kernel)
theorem certified32339707 : Nat.Prime 32339707 := prime_from_table 32339707 12 25 (by decide) (by decide) [2,3,7,7,317,347] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified7
    · exact certified7
    · exact certified317
    · exact certified347) (by decide +kernel) (by decide +kernel)
theorem certified3039932459 : Nat.Prime 3039932459 := prime_from_table 3039932459 2 32 (by decide) (by decide) [2,47,32339707] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact certified2
    · exact certified47
    · exact certified32339707) (by decide +kernel) (by decide +kernel)
theorem certified533321 : Nat.Prime 533321 := prime_from_table 533321 3 20 (by decide) (by decide) [2,2,2,5,67,199] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified5
    · exact certified67
    · exact certified199) (by decide +kernel) (by decide +kernel)
theorem certified1066643 : Nat.Prime 1066643 := prime_from_table 1066643 2 21 (by decide) (by decide) [2,533321] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact certified2
    · exact certified533321) (by decide +kernel) (by decide +kernel)
theorem certified3039932551 : Nat.Prime 3039932551 := prime_from_table 3039932551 3 32 (by decide) (by decide) [2,3,5,5,19,1066643] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified5
    · exact certified19
    · exact certified1066643) (by decide +kernel) (by decide +kernel)
theorem certified22028497 : Nat.Prime 22028497 := prime_from_table 22028497 5 25 (by decide) (by decide) [2,2,2,2,3,7,53,1237] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified2
    · exact certified3
    · exact certified7
    · exact certified53
    · exact certified1237) (by decide +kernel) (by decide +kernel)
theorem certified3039932587 : Nat.Prime 3039932587 := prime_from_table 3039932587 5 32 (by decide) (by decide) [2,3,23,22028497] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified23
    · exact certified22028497) (by decide +kernel) (by decide +kernel)
theorem certified84391 : Nat.Prime 84391 := prime_from_table 84391 3 17 (by decide) (by decide) [2,3,5,29,97] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified5
    · exact certified29
    · exact certified97) (by decide +kernel) (by decide +kernel)
theorem certified3039932603 : Nat.Prime 3039932603 := prime_from_table 3039932603 2 32 (by decide) (by decide) [2,7,31,83,84391] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified7
    · exact certified31
    · exact certified83
    · exact certified84391) (by decide +kernel) (by decide +kernel)
theorem certified197 : Nat.Prime 197 := prime_from_table 197 2 8 (by decide) (by decide) [2,2,7,7] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified2
    · exact certified7
    · exact certified7) (by decide +kernel) (by decide +kernel)
theorem certified109 : Nat.Prime 109 := by decide +kernel
theorem certified3039932611 : Nat.Prime 3039932611 := prime_from_table 3039932611 3 32 (by decide) (by decide) [2,3,3,5,11,11,13,109,197] (by decide) (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified2
    · exact certified3
    · exact certified3
    · exact certified5
    · exact certified11
    · exact certified11
    · exact certified13
    · exact certified109
    · exact certified197) (by decide +kernel) (by decide +kernel)
theorem sf6079864702 : Squarefree 6079864702 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932351)).mpr ⟨certified2.squarefree,certified3039932351.squarefree⟩
theorem sf6079864710 : Squarefree 6079864710 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932355)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310785)).mpr ⟨certified3.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 202662157)).mpr ⟨certified5.squarefree,certified202662157.squarefree⟩⟩⟩
theorem sf6079864718 : Squarefree 6079864718 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932359)).mpr ⟨certified2.squarefree,certified3039932359.squarefree⟩
theorem sf6079864738 : Squarefree 6079864738 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932369)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 1051 2892419)).mpr ⟨certified1051.squarefree,certified2892419.squarefree⟩⟩
theorem sf6079864746 : Squarefree 6079864746 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932373)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310791)).mpr ⟨certified3.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 97 10446503)).mpr ⟨certified97.squarefree,certified10446503.squarefree⟩⟩⟩
theorem sf6079864774 : Squarefree 6079864774 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932387)).mpr ⟨certified2.squarefree,certified3039932387.squarefree⟩
theorem sf6079864782 : Squarefree 6079864782 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932391)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310797)).mpr ⟨certified3.squarefree,certified1013310797.squarefree⟩⟩
theorem sf6079864790 : Squarefree 6079864790 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932395)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 607986479)).mpr ⟨certified5.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 29 20965051)).mpr ⟨certified29.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 37 566623)).mpr ⟨certified37.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 53 10691)).mpr ⟨certified53.squarefree,certified10691.squarefree⟩⟩⟩⟩⟩
theorem sf6079864794 : Squarefree 6079864794 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932397)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310799)).mpr ⟨certified3.squarefree,certified1013310799.squarefree⟩⟩
theorem sf6079864802 : Squarefree 6079864802 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932401)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 11 276357491)).mpr ⟨certified11.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 17 16256323)).mpr ⟨certified17.squarefree,certified16256323.squarefree⟩⟩⟩
theorem sf6079864810 : Squarefree 6079864810 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932405)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 607986481)).mpr ⟨certified5.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 7793 78017)).mpr ⟨certified7793.squarefree,certified78017.squarefree⟩⟩⟩
theorem sf6079864818 : Squarefree 6079864818 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932409)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310803)).mpr ⟨certified3.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5297 191299)).mpr ⟨certified5297.squarefree,certified191299.squarefree⟩⟩⟩
theorem sf6079864830 : Squarefree 6079864830 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932415)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310805)).mpr ⟨certified3.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 202662161)).mpr ⟨certified5.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 13 15589397)).mpr ⟨certified13.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 983 15859)).mpr ⟨certified983.squarefree,certified15859.squarefree⟩⟩⟩⟩⟩
theorem sf6079864846 : Squarefree 6079864846 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932423)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 11 276357493)).mpr ⟨certified11.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 677 408209)).mpr ⟨certified677.squarefree,certified408209.squarefree⟩⟩⟩
theorem sf6079864862 : Squarefree 6079864862 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932431)).mpr ⟨certified2.squarefree,certified3039932431.squarefree⟩
theorem sf6079864874 : Squarefree 6079864874 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932437)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 9391 323707)).mpr ⟨certified9391.squarefree,certified323707.squarefree⟩⟩
theorem sf6079864886 : Squarefree 6079864886 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932443)).mpr ⟨certified2.squarefree,certified3039932443.squarefree⟩
theorem sf6079864890 : Squarefree 6079864890 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932445)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310815)).mpr ⟨certified3.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 202662163)).mpr ⟨certified5.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 11 18423833)).mpr ⟨certified11.squarefree,certified18423833.squarefree⟩⟩⟩⟩
theorem sf6079864902 : Squarefree 6079864902 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932451)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310817)).mpr ⟨certified3.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 499 2030683)).mpr ⟨certified499.squarefree,certified2030683.squarefree⟩⟩⟩
theorem sf6079864910 : Squarefree 6079864910 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932455)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 607986491)).mpr ⟨certified5.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 7 86855213)).mpr ⟨certified7.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 19 4571327)).mpr ⟨certified19.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 761 6007)).mpr ⟨certified761.squarefree,certified6007.squarefree⟩⟩⟩⟩⟩
theorem sf6079864918 : Squarefree 6079864918 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932459)).mpr ⟨certified2.squarefree,certified3039932459.squarefree⟩
theorem sf6079864938 : Squarefree 6079864938 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932469)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310823)).mpr ⟨certified3.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 7 144758689)).mpr ⟨certified7.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 17 8515217)).mpr ⟨certified17.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 37 230141)).mpr ⟨certified37.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 373 617)).mpr ⟨certified373.squarefree,certified617.squarefree⟩⟩⟩⟩⟩⟩
theorem sf6079864946 : Squarefree 6079864946 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932473)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 271 11217463)).mpr ⟨certified271.squarefree,certified11217463.squarefree⟩⟩
theorem sf6079864954 : Squarefree 6079864954 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932477)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 179 16982863)).mpr ⟨certified179.squarefree,certified16982863.squarefree⟩⟩
theorem sf6079864962 : Squarefree 6079864962 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932481)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310827)).mpr ⟨certified3.squarefree,certified1013310827.squarefree⟩⟩
theorem sf6079864970 : Squarefree 6079864970 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932485)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 607986497)).mpr ⟨certified5.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 1289 471673)).mpr ⟨certified1289.squarefree,certified471673.squarefree⟩⟩⟩
theorem sf6079864974 : Squarefree 6079864974 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932487)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310829)).mpr ⟨certified3.squarefree,certified1013310829.squarefree⟩⟩
theorem sf6079864982 : Squarefree 6079864982 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932491)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 38281 79411)).mpr ⟨certified38281.squarefree,certified79411.squarefree⟩⟩
theorem sf6079864990 : Squarefree 6079864990 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932495)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 607986499)).mpr ⟨certified5.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 41 14828939)).mpr ⟨certified41.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3623 4093)).mpr ⟨certified3623.squarefree,certified4093.squarefree⟩⟩⟩⟩
theorem sf6079864994 : Squarefree 6079864994 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932497)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 7 434276071)).mpr ⟨certified7.squarefree,certified434276071.squarefree⟩⟩
theorem sf6079864998 : Squarefree 6079864998 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932499)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310833)).mpr ⟨certified3.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 61 16611653)).mpr ⟨certified61.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 449 36997)).mpr ⟨certified449.squarefree,certified36997.squarefree⟩⟩⟩⟩
theorem sf6079865010 : Squarefree 6079865010 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932505)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310835)).mpr ⟨certified3.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 202662167)).mpr ⟨certified5.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 47 4311961)).mpr ⟨certified47.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 89 48449)).mpr ⟨certified89.squarefree,certified48449.squarefree⟩⟩⟩⟩⟩
theorem sf6079865018 : Squarefree 6079865018 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932509)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 31 98062339)).mpr ⟨certified31.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 67 1463617)).mpr ⟨certified67.squarefree,certified1463617.squarefree⟩⟩⟩
theorem sf6079865030 : Squarefree 6079865030 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932515)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 607986503)).mpr ⟨certified5.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 43 14139221)).mpr ⟨certified43.squarefree,certified14139221.squarefree⟩⟩⟩
theorem sf6079865034 : Squarefree 6079865034 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932517)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310839)).mpr ⟨certified3.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 23 44056993)).mpr ⟨certified23.squarefree,certified44056993.squarefree⟩⟩⟩
theorem sf6079865042 : Squarefree 6079865042 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932521)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 71 42815951)).mpr ⟨certified71.squarefree,certified42815951.squarefree⟩⟩
theorem sf6079865046 : Squarefree 6079865046 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932523)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310841)).mpr ⟨certified3.squarefree,certified1013310841.squarefree⟩⟩
theorem sf6079865054 : Squarefree 6079865054 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932527)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 463 6565729)).mpr ⟨certified463.squarefree,certified6565729.squarefree⟩⟩
theorem sf6079865062 : Squarefree 6079865062 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932531)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 19 159996449)).mpr ⟨certified19.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2053 77933)).mpr ⟨certified2053.squarefree,certified77933.squarefree⟩⟩⟩
theorem sf6079865070 : Squarefree 6079865070 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932535)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310845)).mpr ⟨certified3.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 202662169)).mpr ⟨certified5.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 251 807419)).mpr ⟨certified251.squarefree,certified807419.squarefree⟩⟩⟩⟩
theorem sf6079865102 : Squarefree 6079865102 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932551)).mpr ⟨certified2.squarefree,certified3039932551.squarefree⟩
theorem sf6079865138 : Squarefree 6079865138 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932569)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 19 159996451)).mpr ⟨certified19.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 29 5517119)).mpr ⟨certified29.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 977 5647)).mpr ⟨certified977.squarefree,certified5647.squarefree⟩⟩⟩⟩
theorem sf6079865154 : Squarefree 6079865154 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932577)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310859)).mpr ⟨certified3.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 11 92119169)).mpr ⟨certified11.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 41 2246809)).mpr ⟨certified41.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 263 8543)).mpr ⟨certified263.squarefree,certified8543.squarefree⟩⟩⟩⟩⟩
theorem sf6079865162 : Squarefree 6079865162 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932581)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 7 434276083)).mpr ⟨certified7.squarefree,certified434276083.squarefree⟩⟩
theorem sf6079865174 : Squarefree 6079865174 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932587)).mpr ⟨certified2.squarefree,certified3039932587.squarefree⟩
theorem sf6079865190 : Squarefree 6079865190 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932595)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310865)).mpr ⟨certified3.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 5 202662173)).mpr ⟨certified5.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 7 28951739)).mpr ⟨certified7.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 107 270577)).mpr ⟨certified107.squarefree,certified270577.squarefree⟩⟩⟩⟩⟩
theorem sf6079865198 : Squarefree 6079865198 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932599)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 11 276357509)).mpr ⟨certified11.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 47 5879947)).mpr ⟨certified47.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 683 8609)).mpr ⟨certified683.squarefree,certified8609.squarefree⟩⟩⟩⟩
theorem sf6079865206 : Squarefree 6079865206 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932603)).mpr ⟨certified2.squarefree,certified3039932603.squarefree⟩
theorem sf6079865214 : Squarefree 6079865214 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932607)).mpr ⟨certified2.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 3 1013310869)).mpr ⟨certified3.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 19 53332151)).mpr ⟨certified19.squarefree,(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 53 1006267)).mpr ⟨certified53.squarefree,certified1006267.squarefree⟩⟩⟩⟩
theorem sf6079865222 : Squarefree 6079865222 := (Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 3039932611)).mpr ⟨certified2.squarefree,certified3039932611.squarefree⟩
def primes : List ℕ := [3039932351,3039932359,3039932387,3039932431,3039932443,3039932459,3039932551,3039932587,3039932603,3039932611]
theorem members_prime : ∀ p∈primes,Nat.Prime p := by
    intro u hu
    simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified3039932351
    · exact certified3039932359
    · exact certified3039932387
    · exact certified3039932431
    · exact certified3039932443
    · exact certified3039932459
    · exact certified3039932551
    · exact certified3039932587
    · exact certified3039932603
    · exact certified3039932611
theorem good {p q : ℕ} (h : p∈primes) (h' : q∈primes) : Squarefree (p+q) := by
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at h h'
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf6079864702
    · exact sf6079864710
    · exact sf6079864738
    · exact sf6079864782
    · exact sf6079864794
    · exact sf6079864810
    · exact sf6079864902
    · exact sf6079864938
    · exact sf6079864954
    · exact sf6079864962
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf6079864710
    · exact sf6079864718
    · exact sf6079864746
    · exact sf6079864790
    · exact sf6079864802
    · exact sf6079864818
    · exact sf6079864910
    · exact sf6079864946
    · exact sf6079864962
    · exact sf6079864970
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf6079864738
    · exact sf6079864746
    · exact sf6079864774
    · exact sf6079864818
    · exact sf6079864830
    · exact sf6079864846
    · exact sf6079864938
    · exact sf6079864974
    · exact sf6079864990
    · exact sf6079864998
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf6079864782
    · exact sf6079864790
    · exact sf6079864818
    · exact sf6079864862
    · exact sf6079864874
    · exact sf6079864890
    · exact sf6079864982
    · exact sf6079865018
    · exact sf6079865034
    · exact sf6079865042
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf6079864794
    · exact sf6079864802
    · exact sf6079864830
    · exact sf6079864874
    · exact sf6079864886
    · exact sf6079864902
    · exact sf6079864994
    · exact sf6079865030
    · exact sf6079865046
    · exact sf6079865054
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf6079864810
    · exact sf6079864818
    · exact sf6079864846
    · exact sf6079864890
    · exact sf6079864902
    · exact sf6079864918
    · exact sf6079865010
    · exact sf6079865046
    · exact sf6079865062
    · exact sf6079865070
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf6079864902
    · exact sf6079864910
    · exact sf6079864938
    · exact sf6079864982
    · exact sf6079864994
    · exact sf6079865010
    · exact sf6079865102
    · exact sf6079865138
    · exact sf6079865154
    · exact sf6079865162
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf6079864938
    · exact sf6079864946
    · exact sf6079864974
    · exact sf6079865018
    · exact sf6079865030
    · exact sf6079865046
    · exact sf6079865138
    · exact sf6079865174
    · exact sf6079865190
    · exact sf6079865198
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf6079864954
    · exact sf6079864962
    · exact sf6079864990
    · exact sf6079865034
    · exact sf6079865046
    · exact sf6079865062
    · exact sf6079865154
    · exact sf6079865190
    · exact sf6079865206
    · exact sf6079865214
  · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sf6079864962
    · exact sf6079864970
    · exact sf6079864998
    · exact sf6079865042
    · exact sf6079865054
    · exact sf6079865070
    · exact sf6079865162
    · exact sf6079865198
    · exact sf6079865214
    · exact sf6079865222
def divisor (i : ℕ) : ℕ := (if i<130 then (if i<65 then (if i<32 then (if i<16 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then 0 else 2) else (if i<3 then 83 else 2)) else (if i<6 then (if i<5 then 3 else 2) else (if i<7 then 7 else 2))) else (if i<12 then (if i<10 then (if i<9 then 0 else 2) else (if i<11 then 3 else 2)) else (if i<14 then (if i<13 then 13 else 2) else (if i<15 then 5 else 2)))) else (if i<24 then (if i<20 then (if i<18 then (if i<17 then 3 else 2) else (if i<19 then 1051 else 2)) else (if i<22 then (if i<21 then 7 else 2) else (if i<23 then 3 else 2))) else (if i<28 then (if i<26 then (if i<25 then 5 else 2) else (if i<27 then 61 else 2)) else (if i<30 then (if i<29 then 3 else 2) else (if i<31 then 107 else 2))))) else (if i<48 then (if i<40 then (if i<36 then (if i<34 then (if i<33 then 823 else 2) else (if i<35 then 3 else 2)) else (if i<38 then (if i<37 then 0 else 2) else (if i<39 then 13 else 2))) else (if i<44 then (if i<42 then (if i<41 then 3 else 2) else (if i<43 then 4111 else 2)) else (if i<46 then (if i<45 then 5 else 2) else (if i<47 then 3 else 2)))) else (if i<56 then (if i<52 then (if i<50 then (if i<49 then 7 else 2) else (if i<51 then 11 else 2)) else (if i<54 then (if i<53 then 3 else 2) else (if i<55 then 5 else 2))) else (if i<60 then (if i<58 then (if i<57 then 487 else 2) else (if i<59 then 3 else 2)) else (if i<62 then (if i<61 then 47 else 2) else (if i<63 then 7 else (if i<64 then 2 else 3))))))) else (if i<97 then (if i<81 then (if i<73 then (if i<69 then (if i<67 then (if i<66 then 2 else 19) else (if i<68 then 2 else 149)) else (if i<71 then (if i<70 then 2 else 3) else (if i<72 then 2 else 11))) else (if i<77 then (if i<75 then (if i<74 then 2 else 5) else (if i<76 then 2 else 3)) else (if i<79 then (if i<78 then 2 else 43) else (if i<80 then 2 else 0)))) else (if i<89 then (if i<85 then (if i<83 then (if i<82 then 2 else 3) else (if i<84 then 2 else 5)) else (if i<87 then (if i<86 then 2 else 9391) else (if i<88 then 2 else 3))) else (if i<93 then (if i<91 then (if i<90 then 2 else 7) else (if i<92 then 2 else 0)) else (if i<95 then (if i<94 then 2 else 3) else (if i<96 then 2 else 31))))) else (if i<113 then (if i<105 then (if i<101 then (if i<99 then (if i<98 then 2 else 653) else (if i<100 then 2 else 3)) else (if i<103 then (if i<102 then 2 else 29) else (if i<104 then 2 else 5))) else (if i<109 then (if i<107 then (if i<106 then 2 else 3) else (if i<108 then 2 else 0)) else (if i<111 then (if i<110 then 2 else 59) else (if i<112 then 2 else 3)))) else (if i<121 then (if i<117 then (if i<115 then (if i<114 then 2 else 5) else (if i<116 then 2 else 11)) else (if i<119 then (if i<118 then 2 else 3) else (if i<120 then 2 else 23))) else (if i<125 then (if i<123 then (if i<122 then 2 else 271) else (if i<124 then 2 else 3)) else (if i<127 then (if i<126 then 2 else 179) else (if i<128 then 2 else (if i<129 then 401 else 2)))))))) else (if i<195 then (if i<162 then (if i<146 then (if i<138 then (if i<134 then (if i<132 then (if i<131 then 3 else 2) else (if i<133 then 7 else 2)) else (if i<136 then (if i<135 then 5 else 2) else (if i<137 then 3 else 2))) else (if i<142 then (if i<140 then (if i<139 then 11 else 2) else (if i<141 then 38281 else 2)) else (if i<144 then (if i<143 then 3 else 2) else (if i<145 then 5 else 2)))) else (if i<154 then (if i<150 then (if i<148 then (if i<147 then 7 else 2) else (if i<149 then 3 else 2)) else (if i<152 then (if i<151 then 53 else 2) else (if i<153 then 17 else 2))) else (if i<158 then (if i<156 then (if i<155 then 3 else 2) else (if i<157 then 191 else 2)) else (if i<160 then (if i<159 then 31 else 2) else (if i<161 then 3 else 2))))) else (if i<178 then (if i<170 then (if i<166 then (if i<164 then (if i<163 then 283 else 2) else (if i<165 then 5 else 2)) else (if i<168 then (if i<167 then 3 else 2) else (if i<169 then 13 else 2))) else (if i<174 then (if i<172 then (if i<171 then 71 else 2) else (if i<173 then 3 else 2)) else (if i<176 then (if i<175 then 5 else 2) else (if i<177 then 463 else 2)))) else (if i<186 then (if i<182 then (if i<180 then (if i<179 then 3 else 2) else (if i<181 then 19 else 2)) else (if i<184 then (if i<183 then 11 else 2) else (if i<185 then 3 else 2))) else (if i<190 then (if i<188 then (if i<187 then 17 else 2) else (if i<189 then 7 else 2)) else (if i<192 then (if i<191 then 3 else 2) else (if i<193 then 37 else (if i<194 then 2 else 5))))))) else (if i<228 then (if i<211 then (if i<203 then (if i<199 then (if i<197 then (if i<196 then 2 else 3) else (if i<198 then 2 else 20707)) else (if i<201 then (if i<200 then 2 else 0) else (if i<202 then 2 else 3))) else (if i<207 then (if i<205 then (if i<204 then 2 else 5) else (if i<206 then 2 else 199)) else (if i<209 then (if i<208 then 2 else 3) else (if i<210 then 2 else 79)))) else (if i<219 then (if i<215 then (if i<213 then (if i<212 then 2 else 23) else (if i<214 then 2 else 3)) else (if i<217 then (if i<216 then 2 else 7) else (if i<218 then 2 else 19))) else (if i<223 then (if i<221 then (if i<220 then 2 else 3) else (if i<222 then 2 else 1151)) else (if i<225 then (if i<224 then 2 else 5) else (if i<226 then 2 else (if i<227 then 3 else 2)))))) else (if i<244 then (if i<236 then (if i<232 then (if i<230 then (if i<229 then 59 else 2) else (if i<231 then 7 else 2)) else (if i<234 then (if i<233 then 3 else 2) else (if i<235 then 5 else 2))) else (if i<240 then (if i<238 then (if i<237 then 0 else 2) else (if i<239 then 3 else 2)) else (if i<242 then (if i<241 then 613 else 2) else (if i<243 then 137 else 2)))) else (if i<252 then (if i<248 then (if i<246 then (if i<245 then 3 else 2) else (if i<247 then 13 else 2)) else (if i<250 then (if i<249 then 11 else 2) else (if i<251 then 3 else 2))) else (if i<256 then (if i<254 then (if i<253 then 0 else 2) else (if i<255 then 5 else 2)) else (if i<258 then (if i<257 then 3 else 2) else (if i<259 then 7 else (if i<260 then 2 else 0)))))))))
def covers (i : ℕ) : Bool := decide (3039932351+i ∈ primes) || (decide (2≤divisor i) && decide (divisor i<3039932351+i) && decide ((3039932351+i)%(divisor i)=0))
theorem segment : (List.range 261).all covers=true := by decide +kernel
theorem all_primes {p : ℕ} (h : p.Prime) (ha : 3039932351≤p) (hb : p≤3039932611) : p∈primes := by
  have hh := List.all_eq_true.mp segment (p-3039932351) (List.mem_range.mpr (by omega))
  simp only [covers,show 3039932351+(p-3039932351)=p by omega,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases hh with hmem | ⟨⟨hlo,hhi⟩,hd⟩
  · exact hmem
  · rcases h.eq_one_or_self_of_dvd _ (Nat.dvd_iff_mod_eq_zero.mpr hd) with e|e <;> omega
theorem ranked : ∃ n : ℕ, 0<n ∧ (∀ i≤9, 3039932351≤Nat.nth Nat.Prime (n+i-1) ∧ Nat.nth Nat.Prime (n+i-1)≤3039932611) ∧
    (∀ i≤9, ∀ j≤9, Squarefree (Nat.nth Nat.Prime (n+i-1)+Nat.nth Nat.Prime (n+j-1))) := by
  have bounds : primes.all (fun p => decide (3039932351≤p ∧ p≤3039932611))=true := by decide +kernel
  have subset : primes.toFinset ⊆ (Finset.Icc 3039932351 3039932611).filter Nat.Prime := by
    intro p hp
    have mem := List.mem_toFinset.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (of_decide_eq_true (List.all_eq_true.mp bounds p mem)),members_prime p mem⟩
  have card : 10 ≤ primes.toFinset.card := by decide +kernel
  obtain ⟨n,hn,hr,_⟩ := OMA.RankedPrimeWindow.consecutive_primes_of_card (m:=9) (card.trans (Finset.card_le_card subset))
  refine ⟨n,hn,hr,?_⟩
  intro i hi j hj
  exact good (all_primes (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _) (hr i hi).1 (hr i hi).2) (all_primes (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _) (hr j hj).1 (hr j hj).2)
#print axioms ranked
end OMA.WindowTen
