import DigitPratt
import DigitRunObstruction
namespace DigitalPrimeRuns
private theorem p2 : Nat.Prime 2 := by decide +kernel
private theorem p3 : Nat.Prime 3 := by decide +kernel
private theorem p5 : Nat.Prime 5 := by decide +kernel
private theorem p7 : Nat.Prime 7 := by decide +kernel
private theorem p11 : Nat.Prime 11 := by decide +kernel
private theorem p13 : Nat.Prime 13 := by decide +kernel
private theorem p17 : Nat.Prime 17 := by decide +kernel
private theorem p19 : Nat.Prime 19 := by decide +kernel
private theorem p23 : Nat.Prime 23 := by decide +kernel
private theorem p29 : Nat.Prime 29 := by decide +kernel
private theorem p31 : Nat.Prime 31 := by decide +kernel
private theorem p37 : Nat.Prime 37 := by decide +kernel
private theorem p41 : Nat.Prime 41 := by decide +kernel
private theorem p43 : Nat.Prime 43 := by decide +kernel
private theorem p47 : Nat.Prime 47 := by decide +kernel
private theorem p53 : Nat.Prime 53 := by decide +kernel
private theorem p59 : Nat.Prime 59 := by decide +kernel
private theorem p61 : Nat.Prime 61 := by decide +kernel
private theorem p67 : Nat.Prime 67 := by decide +kernel
private theorem p71 : Nat.Prime 71 := by decide +kernel
private theorem p73 : Nat.Prime 73 := by decide +kernel
private theorem p79 : Nat.Prime 79 := by decide +kernel
private theorem p83 : Nat.Prime 83 := by decide +kernel
private theorem p89 : Nat.Prime 89 := by decide +kernel
private theorem p97 : Nat.Prime 97 := by decide +kernel
private theorem p101 : Nat.Prime 101 := by decide +kernel
private theorem p103 : Nat.Prime 103 := by decide +kernel
private theorem p107 : Nat.Prime 107 := by decide +kernel
private theorem p109 : Nat.Prime 109 := by decide +kernel
private theorem p127 : Nat.Prime 127 := by decide +kernel
private theorem p131 : Nat.Prime 131 := by decide +kernel
private theorem p137 : Nat.Prime 137 := by decide +kernel
private theorem p139 : Nat.Prime 139 := by decide +kernel
private theorem p149 : Nat.Prime 149 := by decide +kernel
private theorem p157 : Nat.Prime 157 := by decide +kernel
private theorem p163 : Nat.Prime 163 := by decide +kernel
private theorem p167 : Nat.Prime 167 := by decide +kernel
private theorem p173 : Nat.Prime 173 := by decide +kernel
private theorem p179 : Nat.Prime 179 := by decide +kernel
private theorem p181 : Nat.Prime 181 := by decide +kernel
private theorem p191 : Nat.Prime 191 := by decide +kernel
private theorem p193 : Nat.Prime 193 := by decide +kernel
private theorem p197 : Nat.Prime 197 := by decide +kernel
private theorem p199 : Nat.Prime 199 := by decide +kernel
private theorem p223 : Nat.Prime 223 := by decide +kernel
private theorem p227 : Nat.Prime 227 := by decide +kernel
private theorem p229 : Nat.Prime 229 := by decide +kernel
private theorem p233 : Nat.Prime 233 := by decide +kernel
private theorem p241 : Nat.Prime 241 := by decide +kernel
private theorem p251 : Nat.Prime 251 := by decide +kernel
private theorem p257 : Nat.Prime 257 :=
  prime_by_cert 257 3 [2,2,2,2,2,2,2,2]
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,trivial⟩ (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  prime_by_cert 263 5 [2,131]
    ⟨p2,p131,trivial⟩ (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  prime_by_cert 269 2 [2,2,67]
    ⟨p2,p2,p67,trivial⟩ (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  prime_by_cert 271 6 [2,3,3,3,5]
    ⟨p2,p3,p3,p3,p5,trivial⟩ (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  prime_by_cert 277 5 [2,2,3,23]
    ⟨p2,p2,p3,p23,trivial⟩ (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  prime_by_cert 281 3 [2,2,2,5,7]
    ⟨p2,p2,p2,p5,p7,trivial⟩ (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  prime_by_cert 283 3 [2,3,47]
    ⟨p2,p3,p47,trivial⟩ (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  prime_by_cert 293 2 [2,2,73]
    ⟨p2,p2,p73,trivial⟩ (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  prime_by_cert 307 5 [2,3,3,17]
    ⟨p2,p3,p3,p17,trivial⟩ (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  prime_by_cert 313 10 [2,2,2,3,13]
    ⟨p2,p2,p2,p3,p13,trivial⟩ (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  prime_by_cert 331 3 [2,3,5,11]
    ⟨p2,p3,p5,p11,trivial⟩ (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  prime_by_cert 337 10 [2,2,2,2,3,7]
    ⟨p2,p2,p2,p2,p3,p7,trivial⟩ (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  prime_by_cert 347 2 [2,173]
    ⟨p2,p173,trivial⟩ (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  prime_by_cert 349 2 [2,2,3,29]
    ⟨p2,p2,p3,p29,trivial⟩ (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  prime_by_cert 353 3 [2,2,2,2,2,11]
    ⟨p2,p2,p2,p2,p2,p11,trivial⟩ (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  prime_by_cert 359 7 [2,179]
    ⟨p2,p179,trivial⟩ (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  prime_by_cert 367 6 [2,3,61]
    ⟨p2,p3,p61,trivial⟩ (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  prime_by_cert 373 2 [2,2,3,31]
    ⟨p2,p2,p3,p31,trivial⟩ (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  prime_by_cert 379 2 [2,3,3,3,7]
    ⟨p2,p3,p3,p3,p7,trivial⟩ (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  prime_by_cert 383 5 [2,191]
    ⟨p2,p191,trivial⟩ (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  prime_by_cert 397 5 [2,2,3,3,11]
    ⟨p2,p2,p3,p3,p11,trivial⟩ (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  prime_by_cert 401 3 [2,2,2,2,5,5]
    ⟨p2,p2,p2,p2,p5,p5,trivial⟩ (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  prime_by_cert 421 2 [2,2,3,5,7]
    ⟨p2,p2,p3,p5,p7,trivial⟩ (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  prime_by_cert 431 7 [2,5,43]
    ⟨p2,p5,p43,trivial⟩ (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  prime_by_cert 433 5 [2,2,2,2,3,3,3]
    ⟨p2,p2,p2,p2,p3,p3,p3,trivial⟩ (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  prime_by_cert 449 3 [2,2,2,2,2,2,7]
    ⟨p2,p2,p2,p2,p2,p2,p7,trivial⟩ (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  prime_by_cert 457 13 [2,2,2,3,19]
    ⟨p2,p2,p2,p3,p19,trivial⟩ (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  prime_by_cert 463 3 [2,3,7,11]
    ⟨p2,p3,p7,p11,trivial⟩ (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  prime_by_cert 487 3 [2,3,3,3,3,3]
    ⟨p2,p3,p3,p3,p3,p3,trivial⟩ (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  prime_by_cert 499 7 [2,3,83]
    ⟨p2,p3,p83,trivial⟩ (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  prime_by_cert 509 2 [2,2,127]
    ⟨p2,p2,p127,trivial⟩ (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  prime_by_cert 547 2 [2,3,7,13]
    ⟨p2,p3,p7,p13,trivial⟩ (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  prime_by_cert 571 3 [2,3,5,19]
    ⟨p2,p3,p5,p19,trivial⟩ (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  prime_by_cert 577 5 [2,2,2,2,2,2,3,3]
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,trivial⟩ (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  prime_by_cert 593 3 [2,2,2,2,37]
    ⟨p2,p2,p2,p2,p37,trivial⟩ (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  prime_by_cert 599 7 [2,13,23]
    ⟨p2,p13,p23,trivial⟩ (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  prime_by_cert 607 3 [2,3,101]
    ⟨p2,p3,p101,trivial⟩ (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  prime_by_cert 617 3 [2,2,2,7,11]
    ⟨p2,p2,p2,p7,p11,trivial⟩ (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  prime_by_cert 653 2 [2,2,163]
    ⟨p2,p2,p163,trivial⟩ (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  prime_by_cert 659 2 [2,7,47]
    ⟨p2,p7,p47,trivial⟩ (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  prime_by_cert 673 5 [2,2,2,2,2,3,7]
    ⟨p2,p2,p2,p2,p2,p3,p7,trivial⟩ (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  prime_by_cert 677 2 [2,2,13,13]
    ⟨p2,p2,p13,p13,trivial⟩ (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  prime_by_cert 683 5 [2,11,31]
    ⟨p2,p11,p31,trivial⟩ (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  prime_by_cert 709 2 [2,2,3,59]
    ⟨p2,p2,p3,p59,trivial⟩ (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  prime_by_cert 719 11 [2,359]
    ⟨p2,p359,trivial⟩ (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  prime_by_cert 743 5 [2,7,53]
    ⟨p2,p7,p53,trivial⟩ (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  prime_by_cert 853 2 [2,2,3,71]
    ⟨p2,p2,p3,p71,trivial⟩ (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  prime_by_cert 863 5 [2,431]
    ⟨p2,p431,trivial⟩ (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  prime_by_cert 883 2 [2,3,3,7,7]
    ⟨p2,p3,p3,p7,p7,trivial⟩ (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  prime_by_cert 911 17 [2,5,7,13]
    ⟨p2,p5,p7,p13,trivial⟩ (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  prime_by_cert 947 2 [2,11,43]
    ⟨p2,p11,p43,trivial⟩ (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  prime_by_cert 953 3 [2,2,2,7,17]
    ⟨p2,p2,p2,p7,p17,trivial⟩ (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  prime_by_cert 997 7 [2,2,3,83]
    ⟨p2,p2,p3,p83,trivial⟩ (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  prime_by_cert 1013 3 [2,2,11,23]
    ⟨p2,p2,p11,p23,trivial⟩ (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  prime_by_cert 1033 5 [2,2,2,3,43]
    ⟨p2,p2,p2,p3,p43,trivial⟩ (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  prime_by_cert 1123 2 [2,3,11,17]
    ⟨p2,p3,p11,p17,trivial⟩ (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  prime_by_cert 1153 5 [2,2,2,2,2,2,2,3,3]
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,trivial⟩ (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  prime_by_cert 1217 3 [2,2,2,2,2,2,19]
    ⟨p2,p2,p2,p2,p2,p2,p19,trivial⟩ (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  prime_by_cert 1259 2 [2,17,37]
    ⟨p2,p17,p37,trivial⟩ (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  prime_by_cert 1321 13 [2,2,2,3,5,11]
    ⟨p2,p2,p2,p3,p5,p11,trivial⟩ (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  prime_by_cert 1399 13 [2,3,233]
    ⟨p2,p3,p233,trivial⟩ (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  prime_by_cert 1451 2 [2,5,5,29]
    ⟨p2,p5,p5,p29,trivial⟩ (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  prime_by_cert 1499 2 [2,7,107]
    ⟨p2,p7,p107,trivial⟩ (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  prime_by_cert 1543 5 [2,3,257]
    ⟨p2,p3,p257,trivial⟩ (by decide +kernel)
private theorem p1559 : Nat.Prime 1559 :=
  prime_by_cert 1559 19 [2,19,41]
    ⟨p2,p19,p41,trivial⟩ (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  prime_by_cert 1609 7 [2,2,2,3,67]
    ⟨p2,p2,p2,p3,p67,trivial⟩ (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  prime_by_cert 1709 3 [2,2,7,61]
    ⟨p2,p2,p7,p61,trivial⟩ (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  prime_by_cert 1723 3 [2,3,7,41]
    ⟨p2,p3,p7,p41,trivial⟩ (by decide +kernel)
private theorem p1753 : Nat.Prime 1753 :=
  prime_by_cert 1753 7 [2,2,2,3,73]
    ⟨p2,p2,p2,p3,p73,trivial⟩ (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  prime_by_cert 1777 5 [2,2,2,2,3,37]
    ⟨p2,p2,p2,p2,p3,p37,trivial⟩ (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  prime_by_cert 1823 5 [2,911]
    ⟨p2,p911,trivial⟩ (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  prime_by_cert 1873 10 [2,2,2,2,3,3,13]
    ⟨p2,p2,p2,p2,p3,p3,p13,trivial⟩ (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  prime_by_cert 1877 2 [2,2,7,67]
    ⟨p2,p2,p7,p67,trivial⟩ (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  prime_by_cert 1901 2 [2,2,5,5,19]
    ⟨p2,p2,p5,p5,p19,trivial⟩ (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  prime_by_cert 1907 2 [2,953]
    ⟨p2,p953,trivial⟩ (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  prime_by_cert 1973 2 [2,2,17,29]
    ⟨p2,p2,p17,p29,trivial⟩ (by decide +kernel)
private theorem p1999 : Nat.Prime 1999 :=
  prime_by_cert 1999 3 [2,3,3,3,37]
    ⟨p2,p3,p3,p3,p37,trivial⟩ (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  prime_by_cert 2153 3 [2,2,2,269]
    ⟨p2,p2,p2,p269,trivial⟩ (by decide +kernel)
private theorem p2267 : Nat.Prime 2267 :=
  prime_by_cert 2267 2 [2,11,103]
    ⟨p2,p11,p103,trivial⟩ (by decide +kernel)
private theorem p2309 : Nat.Prime 2309 :=
  prime_by_cert 2309 2 [2,2,577]
    ⟨p2,p2,p577,trivial⟩ (by decide +kernel)
private theorem p2357 : Nat.Prime 2357 :=
  prime_by_cert 2357 2 [2,2,19,31]
    ⟨p2,p2,p19,p31,trivial⟩ (by decide +kernel)
private theorem p2521 : Nat.Prime 2521 :=
  prime_by_cert 2521 17 [2,2,2,3,3,5,7]
    ⟨p2,p2,p2,p3,p3,p5,p7,trivial⟩ (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  prime_by_cert 2551 6 [2,3,5,5,17]
    ⟨p2,p3,p5,p5,p17,trivial⟩ (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 :=
  prime_by_cert 2689 19 [2,2,2,2,2,2,2,3,7]
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p7,trivial⟩ (by decide +kernel)
private theorem p2729 : Nat.Prime 2729 :=
  prime_by_cert 2729 3 [2,2,2,11,31]
    ⟨p2,p2,p2,p11,p31,trivial⟩ (by decide +kernel)
private theorem p2777 : Nat.Prime 2777 :=
  prime_by_cert 2777 3 [2,2,2,347]
    ⟨p2,p2,p2,p347,trivial⟩ (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  prime_by_cert 2791 6 [2,3,3,5,31]
    ⟨p2,p3,p3,p5,p31,trivial⟩ (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  prime_by_cert 2897 3 [2,2,2,2,181]
    ⟨p2,p2,p2,p2,p181,trivial⟩ (by decide +kernel)
private theorem p2999 : Nat.Prime 2999 :=
  prime_by_cert 2999 17 [2,1499]
    ⟨p2,p1499,trivial⟩ (by decide +kernel)
private theorem p3001 : Nat.Prime 3001 :=
  prime_by_cert 3001 14 [2,2,2,3,5,5,5]
    ⟨p2,p2,p2,p3,p5,p5,p5,trivial⟩ (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  prime_by_cert 3037 2 [2,2,3,11,23]
    ⟨p2,p2,p3,p11,p23,trivial⟩ (by decide +kernel)
private theorem p3041 : Nat.Prime 3041 :=
  prime_by_cert 3041 3 [2,2,2,2,2,5,19]
    ⟨p2,p2,p2,p2,p2,p5,p19,trivial⟩ (by decide +kernel)
private theorem p3079 : Nat.Prime 3079 :=
  prime_by_cert 3079 6 [2,3,3,3,3,19]
    ⟨p2,p3,p3,p3,p3,p19,trivial⟩ (by decide +kernel)
private theorem p3253 : Nat.Prime 3253 :=
  prime_by_cert 3253 2 [2,2,3,271]
    ⟨p2,p2,p3,p271,trivial⟩ (by decide +kernel)
private theorem p3461 : Nat.Prime 3461 :=
  prime_by_cert 3461 2 [2,2,5,173]
    ⟨p2,p2,p5,p173,trivial⟩ (by decide +kernel)
private theorem p3529 : Nat.Prime 3529 :=
  prime_by_cert 3529 17 [2,2,2,3,3,7,7]
    ⟨p2,p2,p2,p3,p3,p7,p7,trivial⟩ (by decide +kernel)
private theorem p3559 : Nat.Prime 3559 :=
  prime_by_cert 3559 3 [2,3,593]
    ⟨p2,p3,p593,trivial⟩ (by decide +kernel)
private theorem p3583 : Nat.Prime 3583 :=
  prime_by_cert 3583 3 [2,3,3,199]
    ⟨p2,p3,p3,p199,trivial⟩ (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  prime_by_cert 3631 15 [2,3,5,11,11]
    ⟨p2,p3,p5,p11,p11,trivial⟩ (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  prime_by_cert 3803 2 [2,1901]
    ⟨p2,p1901,trivial⟩ (by decide +kernel)
private theorem p3881 : Nat.Prime 3881 :=
  prime_by_cert 3881 13 [2,2,2,5,97]
    ⟨p2,p2,p2,p5,p97,trivial⟩ (by decide +kernel)
private theorem p3931 : Nat.Prime 3931 :=
  prime_by_cert 3931 2 [2,3,5,131]
    ⟨p2,p3,p5,p131,trivial⟩ (by decide +kernel)
private theorem p4133 : Nat.Prime 4133 :=
  prime_by_cert 4133 2 [2,2,1033]
    ⟨p2,p2,p1033,trivial⟩ (by decide +kernel)
private theorem p4211 : Nat.Prime 4211 :=
  prime_by_cert 4211 6 [2,5,421]
    ⟨p2,p5,p421,trivial⟩ (by decide +kernel)
private theorem p4219 : Nat.Prime 4219 :=
  prime_by_cert 4219 2 [2,3,19,37]
    ⟨p2,p3,p19,p37,trivial⟩ (by decide +kernel)
private theorem p4889 : Nat.Prime 4889 :=
  prime_by_cert 4889 3 [2,2,2,13,47]
    ⟨p2,p2,p2,p13,p47,trivial⟩ (by decide +kernel)
private theorem p4967 : Nat.Prime 4967 :=
  prime_by_cert 4967 5 [2,13,191]
    ⟨p2,p13,p191,trivial⟩ (by decide +kernel)
private theorem p5021 : Nat.Prime 5021 :=
  prime_by_cert 5021 3 [2,2,5,251]
    ⟨p2,p2,p5,p251,trivial⟩ (by decide +kernel)
private theorem p5051 : Nat.Prime 5051 :=
  prime_by_cert 5051 2 [2,5,5,101]
    ⟨p2,p5,p5,p101,trivial⟩ (by decide +kernel)
private theorem p5119 : Nat.Prime 5119 :=
  prime_by_cert 5119 3 [2,3,853]
    ⟨p2,p3,p853,trivial⟩ (by decide +kernel)
private theorem p5441 : Nat.Prime 5441 :=
  prime_by_cert 5441 3 [2,2,2,2,2,2,5,17]
    ⟨p2,p2,p2,p2,p2,p2,p5,p17,trivial⟩ (by decide +kernel)
private theorem p5471 : Nat.Prime 5471 :=
  prime_by_cert 5471 7 [2,5,547]
    ⟨p2,p5,p547,trivial⟩ (by decide +kernel)
private theorem p5501 : Nat.Prime 5501 :=
  prime_by_cert 5501 2 [2,2,5,5,5,11]
    ⟨p2,p2,p5,p5,p5,p11,trivial⟩ (by decide +kernel)
private theorem p5641 : Nat.Prime 5641 :=
  prime_by_cert 5641 14 [2,2,2,3,5,47]
    ⟨p2,p2,p2,p3,p5,p47,trivial⟩ (by decide +kernel)
private theorem p5711 : Nat.Prime 5711 :=
  prime_by_cert 5711 19 [2,5,571]
    ⟨p2,p5,p571,trivial⟩ (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 :=
  prime_by_cert 6173 2 [2,2,1543]
    ⟨p2,p2,p1543,trivial⟩ (by decide +kernel)
private theorem p6257 : Nat.Prime 6257 :=
  prime_by_cert 6257 3 [2,2,2,2,17,23]
    ⟨p2,p2,p2,p2,p17,p23,trivial⟩ (by decide +kernel)
private theorem p6737 : Nat.Prime 6737 :=
  prime_by_cert 6737 3 [2,2,2,2,421]
    ⟨p2,p2,p2,p2,p421,trivial⟩ (by decide +kernel)
private theorem p6761 : Nat.Prime 6761 :=
  prime_by_cert 6761 3 [2,2,2,5,13,13]
    ⟨p2,p2,p2,p5,p13,p13,trivial⟩ (by decide +kernel)
private theorem p7127 : Nat.Prime 7127 :=
  prime_by_cert 7127 5 [2,7,509]
    ⟨p2,p7,p509,trivial⟩ (by decide +kernel)
private theorem p7219 : Nat.Prime 7219 :=
  prime_by_cert 7219 2 [2,3,3,401]
    ⟨p2,p3,p3,p401,trivial⟩ (by decide +kernel)
private theorem p7477 : Nat.Prime 7477 :=
  prime_by_cert 7477 2 [2,2,3,7,89]
    ⟨p2,p2,p3,p7,p89,trivial⟩ (by decide +kernel)
private theorem p7577 : Nat.Prime 7577 :=
  prime_by_cert 7577 3 [2,2,2,947]
    ⟨p2,p2,p2,p947,trivial⟩ (by decide +kernel)
private theorem p7607 : Nat.Prime 7607 :=
  prime_by_cert 7607 5 [2,3803]
    ⟨p2,p3803,trivial⟩ (by decide +kernel)
private theorem p7621 : Nat.Prime 7621 :=
  prime_by_cert 7621 2 [2,2,3,5,127]
    ⟨p2,p2,p3,p5,p127,trivial⟩ (by decide +kernel)
private theorem p7829 : Nat.Prime 7829 :=
  prime_by_cert 7829 2 [2,2,19,103]
    ⟨p2,p2,p19,p103,trivial⟩ (by decide +kernel)
private theorem p9127 : Nat.Prime 9127 :=
  prime_by_cert 9127 3 [2,3,3,3,13,13]
    ⟨p2,p3,p3,p3,p13,p13,trivial⟩ (by decide +kernel)
private theorem p9241 : Nat.Prime 9241 :=
  prime_by_cert 9241 13 [2,2,2,3,5,7,11]
    ⟨p2,p2,p2,p3,p5,p7,p11,trivial⟩ (by decide +kernel)
private theorem p9281 : Nat.Prime 9281 :=
  prime_by_cert 9281 3 [2,2,2,2,2,2,5,29]
    ⟨p2,p2,p2,p2,p2,p2,p5,p29,trivial⟩ (by decide +kernel)
private theorem p9377 : Nat.Prime 9377 :=
  prime_by_cert 9377 3 [2,2,2,2,2,293]
    ⟨p2,p2,p2,p2,p2,p293,trivial⟩ (by decide +kernel)
private theorem p9791 : Nat.Prime 9791 :=
  prime_by_cert 9791 11 [2,5,11,89]
    ⟨p2,p5,p11,p89,trivial⟩ (by decide +kernel)
private theorem p10037 : Nat.Prime 10037 :=
  prime_by_cert 10037 2 [2,2,13,193]
    ⟨p2,p2,p13,p193,trivial⟩ (by decide +kernel)
private theorem p10639 : Nat.Prime 10639 :=
  prime_by_cert 10639 6 [2,3,3,3,197]
    ⟨p2,p3,p3,p3,p197,trivial⟩ (by decide +kernel)
private theorem p11087 : Nat.Prime 11087 :=
  prime_by_cert 11087 5 [2,23,241]
    ⟨p2,p23,p241,trivial⟩ (by decide +kernel)
private theorem p11981 : Nat.Prime 11981 :=
  prime_by_cert 11981 2 [2,2,5,599]
    ⟨p2,p2,p5,p599,trivial⟩ (by decide +kernel)
private theorem p12401 : Nat.Prime 12401 :=
  prime_by_cert 12401 3 [2,2,2,2,5,5,31]
    ⟨p2,p2,p2,p2,p5,p5,p31,trivial⟩ (by decide +kernel)
private theorem p13421 : Nat.Prime 13421 :=
  prime_by_cert 13421 10 [2,2,5,11,61]
    ⟨p2,p2,p5,p11,p61,trivial⟩ (by decide +kernel)
private theorem p13469 : Nat.Prime 13469 :=
  prime_by_cert 13469 2 [2,2,7,13,37]
    ⟨p2,p2,p7,p13,p37,trivial⟩ (by decide +kernel)
private theorem p13697 : Nat.Prime 13697 :=
  prime_by_cert 13697 3 [2,2,2,2,2,2,2,107]
    ⟨p2,p2,p2,p2,p2,p2,p2,p107,trivial⟩ (by decide +kernel)
private theorem p15937 : Nat.Prime 15937 :=
  prime_by_cert 15937 7 [2,2,2,2,2,2,3,83]
    ⟨p2,p2,p2,p2,p2,p2,p3,p83,trivial⟩ (by decide +kernel)
private theorem p16453 : Nat.Prime 16453 :=
  prime_by_cert 16453 2 [2,2,3,3,457]
    ⟨p2,p2,p3,p3,p457,trivial⟩ (by decide +kernel)
private theorem p17431 : Nat.Prime 17431 :=
  prime_by_cert 17431 3 [2,3,5,7,83]
    ⟨p2,p3,p5,p7,p83,trivial⟩ (by decide +kernel)
private theorem p20021 : Nat.Prime 20021 :=
  prime_by_cert 20021 3 [2,2,5,7,11,13]
    ⟨p2,p2,p5,p7,p11,p13,trivial⟩ (by decide +kernel)
private theorem p20233 : Nat.Prime 20233 :=
  prime_by_cert 20233 5 [2,2,2,3,3,281]
    ⟨p2,p2,p2,p3,p3,p281,trivial⟩ (by decide +kernel)
private theorem p20287 : Nat.Prime 20287 :=
  prime_by_cert 20287 5 [2,3,3,7,7,23]
    ⟨p2,p3,p3,p7,p7,p23,trivial⟩ (by decide +kernel)
private theorem p20509 : Nat.Prime 20509 :=
  prime_by_cert 20509 2 [2,2,3,1709]
    ⟨p2,p2,p3,p1709,trivial⟩ (by decide +kernel)
private theorem p20533 : Nat.Prime 20533 :=
  prime_by_cert 20533 2 [2,2,3,29,59]
    ⟨p2,p2,p3,p29,p59,trivial⟩ (by decide +kernel)
private theorem p20593 : Nat.Prime 20593 :=
  prime_by_cert 20593 5 [2,2,2,2,3,3,11,13]
    ⟨p2,p2,p2,p2,p3,p3,p11,p13,trivial⟩ (by decide +kernel)
private theorem p21391 : Nat.Prime 21391 :=
  prime_by_cert 21391 6 [2,3,5,23,31]
    ⟨p2,p3,p5,p23,p31,trivial⟩ (by decide +kernel)
private theorem p23201 : Nat.Prime 23201 :=
  prime_by_cert 23201 3 [2,2,2,2,2,5,5,29]
    ⟨p2,p2,p2,p2,p2,p5,p5,p29,trivial⟩ (by decide +kernel)
private theorem p23677 : Nat.Prime 23677 :=
  prime_by_cert 23677 5 [2,2,3,1973]
    ⟨p2,p2,p3,p1973,trivial⟩ (by decide +kernel)
private theorem p24281 : Nat.Prime 24281 :=
  prime_by_cert 24281 3 [2,2,2,5,607]
    ⟨p2,p2,p2,p5,p607,trivial⟩ (by decide +kernel)
private theorem p24329 : Nat.Prime 24329 :=
  prime_by_cert 24329 3 [2,2,2,3041]
    ⟨p2,p2,p2,p3041,trivial⟩ (by decide +kernel)
private theorem p26387 : Nat.Prime 26387 :=
  prime_by_cert 26387 2 [2,79,167]
    ⟨p2,p79,p167,trivial⟩ (by decide +kernel)
private theorem p26699 : Nat.Prime 26699 :=
  prime_by_cert 26699 2 [2,7,1907]
    ⟨p2,p7,p1907,trivial⟩ (by decide +kernel)
private theorem p27917 : Nat.Prime 27917 :=
  prime_by_cert 27917 2 [2,2,7,997]
    ⟨p2,p2,p7,p997,trivial⟩ (by decide +kernel)
private theorem p28603 : Nat.Prime 28603 :=
  prime_by_cert 28603 2 [2,3,3,7,227]
    ⟨p2,p3,p3,p7,p227,trivial⟩ (by decide +kernel)
private theorem p29983 : Nat.Prime 29983 :=
  prime_by_cert 29983 5 [2,3,19,263]
    ⟨p2,p3,p19,p263,trivial⟩ (by decide +kernel)
private theorem p32647 : Nat.Prime 32647 :=
  prime_by_cert 32647 3 [2,3,5441]
    ⟨p2,p3,p5441,trivial⟩ (by decide +kernel)
private theorem p32939 : Nat.Prime 32939 :=
  prime_by_cert 32939 2 [2,43,383]
    ⟨p2,p43,p383,trivial⟩ (by decide +kernel)
private theorem p33403 : Nat.Prime 33403 :=
  prime_by_cert 33403 3 [2,3,19,293]
    ⟨p2,p3,p19,p293,trivial⟩ (by decide +kernel)
private theorem p34267 : Nat.Prime 34267 :=
  prime_by_cert 34267 2 [2,3,5711]
    ⟨p2,p3,p5711,trivial⟩ (by decide +kernel)
private theorem p35291 : Nat.Prime 35291 :=
  prime_by_cert 35291 2 [2,5,3529]
    ⟨p2,p5,p3529,trivial⟩ (by decide +kernel)
private theorem p35969 : Nat.Prime 35969 :=
  prime_by_cert 35969 3 [2,2,2,2,2,2,2,281]
    ⟨p2,p2,p2,p2,p2,p2,p2,p281,trivial⟩ (by decide +kernel)
private theorem p37549 : Nat.Prime 37549 :=
  prime_by_cert 37549 2 [2,2,3,3,7,149]
    ⟨p2,p2,p3,p3,p7,p149,trivial⟩ (by decide +kernel)
private theorem p39239 : Nat.Prime 39239 :=
  prime_by_cert 39239 7 [2,23,853]
    ⟨p2,p23,p853,trivial⟩ (by decide +kernel)
private theorem p41231 : Nat.Prime 41231 :=
  prime_by_cert 41231 7 [2,5,7,19,31]
    ⟨p2,p5,p7,p19,p31,trivial⟩ (by decide +kernel)
private theorem p42901 : Nat.Prime 42901 :=
  prime_by_cert 42901 6 [2,2,3,5,5,11,13]
    ⟨p2,p2,p3,p5,p5,p11,p13,trivial⟩ (by decide +kernel)
private theorem p47843 : Nat.Prime 47843 :=
  prime_by_cert 47843 2 [2,19,1259]
    ⟨p2,p19,p1259,trivial⟩ (by decide +kernel)
private theorem p48563 : Nat.Prime 48563 :=
  prime_by_cert 48563 2 [2,24281]
    ⟨p2,p24281,trivial⟩ (by decide +kernel)
private theorem p52631 : Nat.Prime 52631 :=
  prime_by_cert 52631 13 [2,5,19,277]
    ⟨p2,p5,p19,p277,trivial⟩ (by decide +kernel)
private theorem p53897 : Nat.Prime 53897 :=
  prime_by_cert 53897 3 [2,2,2,6737]
    ⟨p2,p2,p2,p6737,trivial⟩ (by decide +kernel)
private theorem p54151 : Nat.Prime 54151 :=
  prime_by_cert 54151 6 [2,3,5,5,19,19]
    ⟨p2,p3,p5,p5,p19,p19,trivial⟩ (by decide +kernel)
private theorem p54559 : Nat.Prime 54559 :=
  prime_by_cert 54559 3 [2,3,3,7,433]
    ⟨p2,p3,p3,p7,p433,trivial⟩ (by decide +kernel)
private theorem p57089 : Nat.Prime 57089 :=
  prime_by_cert 57089 3 [2,2,2,2,2,2,2,2,223]
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p223,trivial⟩ (by decide +kernel)
private theorem p63361 : Nat.Prime 63361 :=
  prime_by_cert 63361 37 [2,2,2,2,2,2,2,3,3,5,11]
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p5,p11,trivial⟩ (by decide +kernel)
private theorem p71887 : Nat.Prime 71887 :=
  prime_by_cert 71887 3 [2,3,11981]
    ⟨p2,p3,p11981,trivial⟩ (by decide +kernel)
private theorem p75169 : Nat.Prime 75169 :=
  prime_by_cert 75169 7 [2,2,2,2,2,3,3,3,3,29]
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p3,p29,trivial⟩ (by decide +kernel)
private theorem p79111 : Nat.Prime 79111 :=
  prime_by_cert 79111 6 [2,3,3,3,5,293]
    ⟨p2,p3,p3,p3,p5,p293,trivial⟩ (by decide +kernel)
private theorem p80527 : Nat.Prime 80527 :=
  prime_by_cert 80527 3 [2,3,13421]
    ⟨p2,p3,p13421,trivial⟩ (by decide +kernel)
private theorem p82463 : Nat.Prime 82463 :=
  prime_by_cert 82463 5 [2,41231]
    ⟨p2,p41231,trivial⟩ (by decide +kernel)
private theorem p101921 : Nat.Prime 101921 :=
  prime_by_cert 101921 11 [2,2,2,2,2,5,7,7,13]
    ⟨p2,p2,p2,p2,p2,p5,p7,p7,p13,trivial⟩ (by decide +kernel)
private theorem p105263 : Nat.Prime 105263 :=
  prime_by_cert 105263 5 [2,52631]
    ⟨p2,p52631,trivial⟩ (by decide +kernel)
private theorem p110573 : Nat.Prime 110573 :=
  prime_by_cert 110573 3 [2,2,7,11,359]
    ⟨p2,p2,p7,p11,p359,trivial⟩ (by decide +kernel)
private theorem p110977 : Nat.Prime 110977 :=
  prime_by_cert 110977 5 [2,2,2,2,2,2,2,3,17,17]
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p17,p17,trivial⟩ (by decide +kernel)
private theorem p123113 : Nat.Prime 123113 :=
  prime_by_cert 123113 3 [2,2,2,11,1399]
    ⟨p2,p2,p2,p11,p1399,trivial⟩ (by decide +kernel)
private theorem p135221 : Nat.Prime 135221 :=
  prime_by_cert 135221 2 [2,2,5,6761]
    ⟨p2,p2,p5,p6761,trivial⟩ (by decide +kernel)
private theorem p144629 : Nat.Prime 144629 :=
  prime_by_cert 144629 2 [2,2,11,19,173]
    ⟨p2,p2,p11,p19,p173,trivial⟩ (by decide +kernel)
private theorem p145207 : Nat.Prime 145207 :=
  prime_by_cert 145207 3 [2,3,3,3,2689]
    ⟨p2,p3,p3,p3,p2689,trivial⟩ (by decide +kernel)
private theorem p146033 : Nat.Prime 146033 :=
  prime_by_cert 146033 3 [2,2,2,2,9127]
    ⟨p2,p2,p2,p2,p9127,trivial⟩ (by decide +kernel)
private theorem p151573 : Nat.Prime 151573 :=
  prime_by_cert 151573 5 [2,2,3,17,743]
    ⟨p2,p2,p3,p17,p743,trivial⟩ (by decide +kernel)
private theorem p160169 : Nat.Prime 160169 :=
  prime_by_cert 160169 3 [2,2,2,20021]
    ⟨p2,p2,p2,p20021,trivial⟩ (by decide +kernel)
private theorem p173473 : Nat.Prime 173473 :=
  prime_by_cert 173473 7 [2,2,2,2,2,3,13,139]
    ⟨p2,p2,p2,p2,p2,p3,p13,p139,trivial⟩ (by decide +kernel)
private theorem p192853 : Nat.Prime 192853 :=
  prime_by_cert 192853 2 [2,2,3,3,11,487]
    ⟨p2,p2,p3,p3,p11,p487,trivial⟩ (by decide +kernel)
private theorem p203141 : Nat.Prime 203141 :=
  prime_by_cert 203141 2 [2,2,5,7,1451]
    ⟨p2,p2,p5,p7,p1451,trivial⟩ (by decide +kernel)
private theorem p203843 : Nat.Prime 203843 :=
  prime_by_cert 203843 2 [2,101921]
    ⟨p2,p101921,trivial⟩ (by decide +kernel)
private theorem p207811 : Nat.Prime 207811 :=
  prime_by_cert 207811 3 [2,3,3,5,2309]
    ⟨p2,p3,p3,p5,p2309,trivial⟩ (by decide +kernel)
private theorem p210527 : Nat.Prime 210527 :=
  prime_by_cert 210527 5 [2,105263]
    ⟨p2,p105263,trivial⟩ (by decide +kernel)
private theorem p211097 : Nat.Prime 211097 :=
  prime_by_cert 211097 3 [2,2,2,26387]
    ⟨p2,p2,p2,p26387,trivial⟩ (by decide +kernel)
private theorem p235673 : Nat.Prime 235673 :=
  prime_by_cert 235673 3 [2,2,2,89,331]
    ⟨p2,p2,p2,p89,p331,trivial⟩ (by decide +kernel)
private theorem p256939 : Nat.Prime 256939 :=
  prime_by_cert 256939 2 [2,3,11,17,229]
    ⟨p2,p3,p11,p17,p229,trivial⟩ (by decide +kernel)
private theorem p270443 : Nat.Prime 270443 :=
  prime_by_cert 270443 2 [2,135221]
    ⟨p2,p135221,trivial⟩ (by decide +kernel)
private theorem p287059 : Nat.Prime 287059 :=
  prime_by_cert 287059 2 [2,3,47843]
    ⟨p2,p3,p47843,trivial⟩ (by decide +kernel)
private theorem p320339 : Nat.Prime 320339 :=
  prime_by_cert 320339 2 [2,160169]
    ⟨p2,p160169,trivial⟩ (by decide +kernel)
private theorem p341701 : Nat.Prime 341701 :=
  prime_by_cert 341701 6 [2,2,3,5,5,17,67]
    ⟨p2,p2,p3,p5,p5,p17,p67,trivial⟩ (by decide +kernel)
private theorem p368129 : Nat.Prime 368129 :=
  prime_by_cert 368129 3 [2,2,2,2,2,2,2,2,2,719]
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p719,trivial⟩ (by decide +kernel)
private theorem p387007 : Nat.Prime 387007 :=
  prime_by_cert 387007 5 [2,3,53,1217]
    ⟨p2,p3,p53,p1217,trivial⟩ (by decide +kernel)
private theorem p394327 : Nat.Prime 394327 :=
  prime_by_cert 394327 3 [2,3,3,19,1153]
    ⟨p2,p3,p3,p19,p1153,trivial⟩ (by decide +kernel)
private theorem p409069 : Nat.Prime 409069 :=
  prime_by_cert 409069 6 [2,2,3,3,11,1033]
    ⟨p2,p2,p3,p3,p11,p1033,trivial⟩ (by decide +kernel)
private theorem p424313 : Nat.Prime 424313 :=
  prime_by_cert 424313 3 [2,2,2,7,7577]
    ⟨p2,p2,p2,p7,p7577,trivial⟩ (by decide +kernel)
private theorem p430013 : Nat.Prime 430013 :=
  prime_by_cert 430013 3 [2,2,11,29,337]
    ⟨p2,p2,p11,p29,p337,trivial⟩ (by decide +kernel)
private theorem p454079 : Nat.Prime 454079 :=
  prime_by_cert 454079 13 [2,89,2551]
    ⟨p2,p89,p2551,trivial⟩ (by decide +kernel)
private theorem p512333 : Nat.Prime 512333 :=
  prime_by_cert 512333 2 [2,2,349,367]
    ⟨p2,p2,p349,p367,trivial⟩ (by decide +kernel)
private theorem p580529 : Nat.Prime 580529 :=
  prime_by_cert 580529 3 [2,2,2,2,13,2791]
    ⟨p2,p2,p2,p2,p13,p2791,trivial⟩ (by decide +kernel)
private theorem p606497 : Nat.Prime 606497 :=
  prime_by_cert 606497 3 [2,2,2,2,2,11,1723]
    ⟨p2,p2,p2,p2,p2,p11,p1723,trivial⟩ (by decide +kernel)
private theorem p675841 : Nat.Prime 675841 :=
  prime_by_cert 675841 7 [2,2,2,2,2,2,2,2,2,2,2,2,3,5,11]
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p11,trivial⟩ (by decide +kernel)
private theorem p692371 : Nat.Prime 692371 :=
  prime_by_cert 692371 2 [2,3,3,5,7,7,157]
    ⟨p2,p3,p3,p5,p7,p7,p157,trivial⟩ (by decide +kernel)
private theorem p726811 : Nat.Prime 726811 :=
  prime_by_cert 726811 2 [2,3,5,7,3461]
    ⟨p2,p3,p5,p7,p3461,trivial⟩ (by decide +kernel)
private theorem p736259 : Nat.Prime 736259 :=
  prime_by_cert 736259 2 [2,368129]
    ⟨p2,p368129,trivial⟩ (by decide +kernel)
private theorem p766273 : Nat.Prime 766273 :=
  prime_by_cert 766273 23 [2,2,2,2,2,2,3,13,307]
    ⟨p2,p2,p2,p2,p2,p2,p3,p13,p307,trivial⟩ (by decide +kernel)
private theorem p791111 : Nat.Prime 791111 :=
  prime_by_cert 791111 23 [2,5,79111]
    ⟨p2,p5,p79111,trivial⟩ (by decide +kernel)
private theorem p796379 : Nat.Prime 796379 :=
  prime_by_cert 796379 6 [2,11,53,683]
    ⟨p2,p11,p53,p683,trivial⟩ (by decide +kernel)
private theorem p854017 : Nat.Prime 854017 :=
  prime_by_cert 854017 7 [2,2,2,2,2,2,2,2,2,2,2,3,139]
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p139,trivial⟩ (by decide +kernel)
private theorem p975901 : Nat.Prime 975901 :=
  prime_by_cert 975901 6 [2,2,3,5,5,3253]
    ⟨p2,p2,p3,p5,p5,p3253,trivial⟩ (by decide +kernel)
private theorem p980593 : Nat.Prime 980593 :=
  prime_by_cert 980593 10 [2,2,2,2,3,31,659]
    ⟨p2,p2,p2,p2,p3,p31,p659,trivial⟩ (by decide +kernel)
private theorem p1027757 : Nat.Prime 1027757 :=
  prime_by_cert 1027757 2 [2,2,256939]
    ⟨p2,p2,p256939,trivial⟩ (by decide +kernel)
private theorem p1083073 : Nat.Prime 1083073 :=
  prime_by_cert 1083073 5 [2,2,2,2,2,2,3,5641]
    ⟨p2,p2,p2,p2,p2,p2,p3,p5641,trivial⟩ (by decide +kernel)
private theorem p1161599 : Nat.Prime 1161599 :=
  prime_by_cert 1161599 17 [2,673,863]
    ⟨p2,p673,p863,trivial⟩ (by decide +kernel)
private theorem p1223059 : Nat.Prime 1223059 :=
  prime_by_cert 1223059 3 [2,3,203843]
    ⟨p2,p3,p203843,trivial⟩ (by decide +kernel)
private theorem p1235167 : Nat.Prime 1235167 :=
  prime_by_cert 1235167 13 [2,3,41,5021]
    ⟨p2,p3,p41,p5021,trivial⟩ (by decide +kernel)
private theorem p1298191 : Nat.Prime 1298191 :=
  prime_by_cert 1298191 3 [2,3,5,109,397]
    ⟨p2,p3,p5,p109,p397,trivial⟩ (by decide +kernel)
private theorem p1638053 : Nat.Prime 1638053 :=
  prime_by_cert 1638053 2 [2,2,13,17,17,109]
    ⟨p2,p2,p13,p17,p17,p109,trivial⟩ (by decide +kernel)
private theorem p1716313 : Nat.Prime 1716313 :=
  prime_by_cert 1716313 10 [2,2,2,3,13,5501]
    ⟨p2,p2,p2,p3,p13,p5501,trivial⟩ (by decide +kernel)
private theorem p1961347 : Nat.Prime 1961347 :=
  prime_by_cert 1961347 2 [2,3,109,2999]
    ⟨p2,p3,p109,p2999,trivial⟩ (by decide +kernel)
private theorem p2069773 : Nat.Prime 2069773 :=
  prime_by_cert 2069773 5 [2,2,3,173,997]
    ⟨p2,p2,p3,p173,p997,trivial⟩ (by decide +kernel)
private theorem p2454787 : Nat.Prime 2454787 :=
  prime_by_cert 2454787 5 [2,3,3,3,3,3,5051]
    ⟨p2,p3,p3,p3,p3,p3,p5051,trivial⟩ (by decide +kernel)
private theorem p2653753 : Nat.Prime 2653753 :=
  prime_by_cert 2653753 5 [2,2,2,3,110573]
    ⟨p2,p2,p2,p3,p110573,trivial⟩ (by decide +kernel)
private theorem p2718277 : Nat.Prime 2718277 :=
  prime_by_cert 2718277 2 [2,2,3,11,20593]
    ⟨p2,p2,p3,p11,p20593,trivial⟩ (by decide +kernel)
private theorem p3073999 : Nat.Prime 3073999 :=
  prime_by_cert 3073999 15 [2,3,512333]
    ⟨p2,p3,p512333,trivial⟩ (by decide +kernel)
private theorem p3076393 : Nat.Prime 3076393 :=
  prime_by_cert 3076393 5 [2,2,2,3,11,43,271]
    ⟨p2,p2,p2,p3,p11,p43,p271,trivial⟩ (by decide +kernel)
private theorem p3097033 : Nat.Prime 3097033 :=
  prime_by_cert 3097033 5 [2,2,2,3,43,3001]
    ⟨p2,p2,p2,p3,p43,p3001,trivial⟩ (by decide +kernel)
private theorem p3163543 : Nat.Prime 3163543 :=
  prime_by_cert 3163543 6 [2,3,103,5119]
    ⟨p2,p3,p103,p5119,trivial⟩ (by decide +kernel)
private theorem p3416069 : Nat.Prime 3416069 :=
  prime_by_cert 3416069 2 [2,2,854017]
    ⟨p2,p2,p854017,trivial⟩ (by decide +kernel)
private theorem p4746667 : Nat.Prime 4746667 :=
  prime_by_cert 4746667 2 [2,3,791111]
    ⟨p2,p3,p791111,trivial⟩ (by decide +kernel)
private theorem p4766557 : Nat.Prime 4766557 :=
  prime_by_cert 4766557 5 [2,2,3,29,13697]
    ⟨p2,p2,p3,p29,p13697,trivial⟩ (by decide +kernel)
private theorem p5713369 : Nat.Prime 5713369 :=
  prime_by_cert 5713369 11 [2,2,2,3,101,2357]
    ⟨p2,p2,p2,p3,p101,p2357,trivial⟩ (by decide +kernel)
private theorem p5855407 : Nat.Prime 5855407 :=
  prime_by_cert 5855407 3 [2,3,975901]
    ⟨p2,p3,p975901,trivial⟩ (by decide +kernel)
private theorem p6538487 : Nat.Prime 6538487 :=
  prime_by_cert 6538487 5 [2,23,307,463]
    ⟨p2,p23,p307,p463,trivial⟩ (by decide +kernel)
private theorem p7051333 : Nat.Prime 7051333 :=
  prime_by_cert 7051333 5 [2,2,3,53,11087]
    ⟨p2,p2,p3,p53,p11087,trivial⟩ (by decide +kernel)
private theorem p7627913 : Nat.Prime 7627913 :=
  prime_by_cert 7627913 3 [2,2,2,47,20287]
    ⟨p2,p2,p2,p47,p20287,trivial⟩ (by decide +kernel)
private theorem p8000633 : Nat.Prime 8000633 :=
  prime_by_cert 8000633 3 [2,2,2,281,3559]
    ⟨p2,p2,p2,p281,p3559,trivial⟩ (by decide +kernel)
private theorem p8168873 : Nat.Prime 8168873 :=
  prime_by_cert 8168873 3 [2,2,2,31,32939]
    ⟨p2,p2,p2,p31,p32939,trivial⟩ (by decide +kernel)
private theorem p8222057 : Nat.Prime 8222057 :=
  prime_by_cert 8222057 3 [2,2,2,1027757]
    ⟨p2,p2,p2,p1027757,trivial⟩ (by decide +kernel)
private theorem p8712421 : Nat.Prime 8712421 :=
  prime_by_cert 8712421 2 [2,2,3,5,145207]
    ⟨p2,p2,p3,p5,p145207,trivial⟩ (by decide +kernel)
private theorem p9556549 : Nat.Prime 9556549 :=
  prime_by_cert 9556549 2 [2,2,3,796379]
    ⟨p2,p2,p3,p796379,trivial⟩ (by decide +kernel)
private theorem p9896987 : Nat.Prime 9896987 :=
  prime_by_cert 9896987 2 [2,11,19,23677]
    ⟨p2,p11,p19,p23677,trivial⟩ (by decide +kernel)
private theorem p10258439 : Nat.Prime 10258439 :=
  prime_by_cert 10258439 7 [2,547,9377]
    ⟨p2,p547,p9377,trivial⟩ (by decide +kernel)
private theorem p10390339 : Nat.Prime 10390339 :=
  prime_by_cert 10390339 2 [2,3,3,7,82463]
    ⟨p2,p3,p3,p7,p82463,trivial⟩ (by decide +kernel)
private theorem p12884321 : Nat.Prime 12884321 :=
  prime_by_cert 12884321 3 [2,2,2,2,2,5,80527]
    ⟨p2,p2,p2,p2,p2,p5,p80527,trivial⟩ (by decide +kernel)
private theorem p14949167 : Nat.Prime 14949167 :=
  prime_by_cert 14949167 5 [2,137,54559]
    ⟨p2,p137,p54559,trivial⟩ (by decide +kernel)
private theorem p21293659 : Nat.Prime 21293659 :=
  prime_by_cert 21293659 2 [2,3,3,3,394327]
    ⟨p2,p3,p3,p3,p394327,trivial⟩ (by decide +kernel)
private theorem p22853477 : Nat.Prime 22853477 :=
  prime_by_cert 22853477 2 [2,2,5713369]
    ⟨p2,p2,p5713369,trivial⟩ (by decide +kernel)
private theorem p22898437 : Nat.Prime 22898437 :=
  prime_by_cert 22898437 2 [2,2,3,11,173473]
    ⟨p2,p2,p3,p11,p173473,trivial⟩ (by decide +kernel)
private theorem p24837277 : Nat.Prime 24837277 :=
  prime_by_cert 24837277 2 [2,2,3,2069773]
    ⟨p2,p2,p3,p2069773,trivial⟩ (by decide +kernel)
private theorem p25521259 : Nat.Prime 25521259 :=
  prime_by_cert 25521259 2 [2,3,7,7,7,12401]
    ⟨p2,p3,p7,p7,p7,p12401,trivial⟩ (by decide +kernel)
private theorem p27913043 : Nat.Prime 27913043 :=
  prime_by_cert 27913043 2 [2,2551,5471]
    ⟨p2,p2551,p5471,trivial⟩ (by decide +kernel)
private theorem p28582711 : Nat.Prime 28582711 :=
  prime_by_cert 28582711 6 [2,3,5,13,83,883]
    ⟨p2,p3,p5,p13,p83,p883,trivial⟩ (by decide +kernel)
private theorem p30877433 : Nat.Prime 30877433 :=
  prime_by_cert 30877433 3 [2,2,2,19,203141]
    ⟨p2,p2,p2,p19,p203141,trivial⟩ (by decide +kernel)
private theorem p37337879 : Nat.Prime 37337879 :=
  prime_by_cert 37337879 13 [2,23,23,35291]
    ⟨p2,p23,p23,p35291,trivial⟩ (by decide +kernel)
private theorem p53239229 : Nat.Prime 53239229 :=
  prime_by_cert 53239229 2 [2,2,7,1013,1877]
    ⟨p2,p2,p7,p1013,p1877,trivial⟩ (by decide +kernel)
private theorem p63690073 : Nat.Prime 63690073 :=
  prime_by_cert 63690073 7 [2,2,2,3,2653753]
    ⟨p2,p2,p2,p3,p2653753,trivial⟩ (by decide +kernel)
private theorem p66543937 : Nat.Prime 66543937 :=
  prime_by_cert 66543937 5 [2,2,2,2,2,2,3,127,2729]
    ⟨p2,p2,p2,p2,p2,p2,p3,p127,p2729,trivial⟩ (by decide +kernel)
private theorem p102085037 : Nat.Prime 102085037 :=
  prime_by_cert 102085037 2 [2,2,25521259]
    ⟨p2,p2,p25521259,trivial⟩ (by decide +kernel)
private theorem p112018633 : Nat.Prime 112018633 :=
  prime_by_cert 112018633 5 [2,2,2,3,11,424313]
    ⟨p2,p2,p2,p3,p11,p424313,trivial⟩ (by decide +kernel)
private theorem p152558261 : Nat.Prime 152558261 :=
  prime_by_cert 152558261 2 [2,2,5,7627913]
    ⟨p2,p2,p5,p7627913,trivial⟩ (by decide +kernel)
private theorem p174434641 : Nat.Prime 174434641 :=
  prime_by_cert 174434641 11 [2,2,2,2,3,5,726811]
    ⟨p2,p2,p2,p2,p3,p5,p726811,trivial⟩ (by decide +kernel)
private theorem p186568747 : Nat.Prime 186568747 :=
  prime_by_cert 186568747 2 [2,3,7,13,341701]
    ⟨p2,p3,p7,p13,p341701,trivial⟩ (by decide +kernel)
private theorem p194372377 : Nat.Prime 194372377 :=
  prime_by_cert 194372377 5 [2,2,2,3,11,736259]
    ⟨p2,p2,p2,p3,p11,p736259,trivial⟩ (by decide +kernel)
private theorem p197170711 : Nat.Prime 197170711 :=
  prime_by_cert 197170711 11 [2,3,5,11,11,29,1873]
    ⟨p2,p3,p5,p11,p11,p29,p1873,trivial⟩ (by decide +kernel)
private theorem p215480207 : Nat.Prime 215480207 :=
  prime_by_cert 215480207 5 [2,1999,53897]
    ⟨p2,p1999,p53897,trivial⟩ (by decide +kernel)
private theorem p253776343 : Nat.Prime 253776343 :=
  prime_by_cert 253776343 3 [2,3,23,199,9241]
    ⟨p2,p3,p23,p199,p9241,trivial⟩ (by decide +kernel)
private theorem p285827111 : Nat.Prime 285827111 :=
  prime_by_cert 285827111 11 [2,5,28582711]
    ⟨p2,p5,p28582711,trivial⟩ (by decide +kernel)
private theorem p408544559 : Nat.Prime 408544559 :=
  prime_by_cert 408544559 11 [2,6257,32647]
    ⟨p2,p6257,p32647,trivial⟩ (by decide +kernel)
private theorem p502104833 : Nat.Prime 502104833 :=
  prime_by_cert 502104833 3 [2,2,2,2,2,2,2,2,1961347]
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p1961347,trivial⟩ (by decide +kernel)
private theorem p561952073 : Nat.Prime 561952073 :=
  prime_by_cert 561952073 3 [2,2,2,11,11,580529]
    ⟨p2,p2,p2,p11,p11,p580529,trivial⟩ (by decide +kernel)
private theorem p723739871 : Nat.Prime 723739871 :=
  prime_by_cert 723739871 14 [2,5,7,241,42901]
    ⟨p2,p5,p7,p241,p42901,trivial⟩ (by decide +kernel)
private theorem p812111177 : Nat.Prime 812111177 :=
  prime_by_cert 812111177 3 [2,2,2,83,1223059]
    ⟨p2,p2,p2,p83,p1223059,trivial⟩ (by decide +kernel)
private theorem p856434413 : Nat.Prime 856434413 :=
  prime_by_cert 856434413 2 [2,2,37,193,29983]
    ⟨p2,p2,p37,p193,p29983,trivial⟩ (by decide +kernel)
private theorem p1160404151 : Nat.Prime 1160404151 :=
  prime_by_cert 1160404151 7 [2,5,5,47,101,4889]
    ⟨p2,p5,p5,p47,p101,p4889,trivial⟩ (by decide +kernel)
private theorem p1183066607 : Nat.Prime 1183066607 :=
  prime_by_cert 1183066607 5 [2,191,3097033]
    ⟨p2,p191,p3097033,trivial⟩ (by decide +kernel)
private theorem p1253424239 : Nat.Prime 1253424239 :=
  prime_by_cert 1253424239 7 [2,11,11,23,23,9791]
    ⟨p2,p11,p11,p23,p23,p9791,trivial⟩ (by decide +kernel)
private theorem p1358607053 : Nat.Prime 1358607053 :=
  prime_by_cert 1358607053 2 [2,2,11,30877433]
    ⟨p2,p2,p11,p30877433,trivial⟩ (by decide +kernel)
private theorem p1579318189 : Nat.Prime 1579318189 :=
  prime_by_cert 1579318189 2 [2,2,3,7,31,606497]
    ⟨p2,p2,p3,p7,p31,p606497,trivial⟩ (by decide +kernel)
private theorem p1646327779 : Nat.Prime 1646327779 :=
  prime_by_cert 1646327779 14 [2,3,709,387007]
    ⟨p2,p3,p709,p387007,trivial⟩ (by decide +kernel)
private theorem p1712868827 : Nat.Prime 1712868827 :=
  prime_by_cert 1712868827 2 [2,856434413]
    ⟨p2,p856434413,trivial⟩ (by decide +kernel)
private theorem p2124728377 : Nat.Prime 2124728377 :=
  prime_by_cert 2124728377 10 [2,2,2,3,1823,48563]
    ⟨p2,p2,p2,p3,p1823,p48563,trivial⟩ (by decide +kernel)
private theorem p4019478193 : Nat.Prime 4019478193 :=
  prime_by_cert 4019478193 5 [2,2,2,2,3,3,27913043]
    ⟨p2,p2,p2,p2,p3,p3,p27913043,trivial⟩ (by decide +kernel)
private theorem p4802397073 : Nat.Prime 4802397073 :=
  prime_by_cert 4802397073 7 [2,2,2,2,3,11,11,11,75169]
    ⟨p2,p2,p2,p2,p3,p11,p11,p11,p75169,trivial⟩ (by decide +kernel)
private theorem p5937382699 : Nat.Prime 5937382699 :=
  prime_by_cert 5937382699 2 [2,3,13,13,5855407]
    ⟨p2,p3,p13,p13,p5855407,trivial⟩ (by decide +kernel)
private theorem p6475369013 : Nat.Prime 6475369013 :=
  prime_by_cert 6475369013 2 [2,2,7,7,1609,20533]
    ⟨p2,p2,p7,p7,p1609,p20533,trivial⟩ (by decide +kernel)
private theorem p7013154661 : Nat.Prime 7013154661 :=
  prime_by_cert 7013154661 10 [2,2,3,5,43,2718277]
    ⟨p2,p2,p3,p5,p43,p2718277,trivial⟩ (by decide +kernel)
private theorem p7335192167 : Nat.Prime 7335192167 :=
  prime_by_cert 7335192167 5 [2,41,197,454079]
    ⟨p2,p41,p197,p454079,trivial⟩ (by decide +kernel)
private theorem p10750984633 : Nat.Prime 10750984633 :=
  prime_by_cert 10750984633 5 [2,2,2,3,3,3,29,1716313]
    ⟨p2,p2,p2,p3,p3,p3,p29,p1716313,trivial⟩ (by decide +kernel)
private theorem p12748370263 : Nat.Prime 12748370263 :=
  prime_by_cert 12748370263 3 [2,3,2124728377]
    ⟨p2,p3,p2124728377,trivial⟩ (by decide +kernel)
private theorem p14601854227 : Nat.Prime 14601854227 :=
  prime_by_cert 14601854227 2 [2,3,41,1777,33403]
    ⟨p2,p3,p41,p1777,p33403,trivial⟩ (by decide +kernel)
private theorem p32610141017 : Nat.Prime 32610141017 :=
  prime_by_cert 32610141017 3 [2,2,2,499,8168873]
    ⟨p2,p2,p2,p499,p8168873,trivial⟩ (by decide +kernel)
private theorem p36202675721 : Nat.Prime 36202675721 :=
  prime_by_cert 36202675721 3 [2,2,2,5,17,53239229]
    ⟨p2,p2,p2,p5,p17,p53239229,trivial⟩ (by decide +kernel)
private theorem p43128570119 : Nat.Prime 43128570119 :=
  prime_by_cert 43128570119 13 [2,53,7127,57089]
    ⟨p2,p53,p7127,p57089,trivial⟩ (by decide +kernel)
private theorem p51700098161 : Nat.Prime 51700098161 :=
  prime_by_cert 51700098161 6 [2,2,2,2,5,101,263,24329]
    ⟨p2,p2,p2,p2,p5,p101,p263,p24329,trivial⟩ (by decide +kernel)
private theorem p60826493701 : Nat.Prime 60826493701 :=
  prime_by_cert 60826493701 6 [2,2,3,3,3,5,5,7,29,110977]
    ⟨p2,p2,p3,p3,p3,p5,p5,p7,p29,p110977,trivial⟩ (by decide +kernel)
private theorem p61916487859 : Nat.Prime 61916487859 :=
  prime_by_cert 61916487859 2 [2,3,3,3,373,3073999]
    ⟨p2,p3,p3,p3,p373,p3073999,trivial⟩ (by decide +kernel)
private theorem p64045270073 : Nat.Prime 64045270073 :=
  prime_by_cert 64045270073 3 [2,2,2,7,7,7,19,199,6173]
    ⟨p2,p2,p2,p7,p7,p7,p19,p199,p6173,trivial⟩ (by decide +kernel)
private theorem p64461663157 : Nat.Prime 64461663157 :=
  prime_by_cert 64461663157 5 [2,2,3,11,47,10390339]
    ⟨p2,p2,p3,p11,p47,p10390339,trivial⟩ (by decide +kernel)
private theorem p86199046517 : Nat.Prime 86199046517 :=
  prime_by_cert 86199046517 2 [2,2,11,17,4967,23201]
    ⟨p2,p2,p11,p17,p4967,p23201,trivial⟩ (by decide +kernel)
private theorem p99423795301 : Nat.Prime 99423795301 :=
  prime_by_cert 99423795301 2 [2,2,3,5,5,47,7051333]
    ⟨p2,p2,p3,p5,p5,p47,p7051333,trivial⟩ (by decide +kernel)
private theorem p103624876477 : Nat.Prime 103624876477 :=
  prime_by_cert 103624876477 2 [2,2,3,3,3,11,23,101,37549]
    ⟨p2,p2,p3,p3,p3,p11,p23,p101,p37549,trivial⟩ (by decide +kernel)
private theorem p129988179499 : Nat.Prime 129988179499 :=
  prime_by_cert 129988179499 2 [2,3,2267,9556549]
    ⟨p2,p3,p2267,p9556549,trivial⟩ (by decide +kernel)
private theorem p222222668669 : Nat.Prime 222222668669 :=
  prime_by_cert 222222668669 2 [2,2,7,11,13,1543,35969]
    ⟨p2,p2,p7,p11,p13,p1543,p35969,trivial⟩ (by decide +kernel)
private theorem p254524610687 : Nat.Prime 254524610687 :=
  prime_by_cert 254524610687 5 [2,26699,4766557]
    ⟨p2,p26699,p4766557,trivial⟩ (by decide +kernel)
private theorem p267679683913 : Nat.Prime 267679683913 :=
  prime_by_cert 267679683913 7 [2,2,2,3,29,227,431,3931]
    ⟨p2,p2,p2,p3,p29,p227,p431,p3931,trivial⟩ (by decide +kernel)
private theorem p366047894123 : Nat.Prime 366047894123 :=
  prime_by_cert 366047894123 2 [2,17,19,73,2521,3079]
    ⟨p2,p17,p19,p73,p2521,p3079,trivial⟩ (by decide +kernel)
private theorem p413103877757 : Nat.Prime 413103877757 :=
  prime_by_cert 413103877757 2 [2,2,89,1160404151]
    ⟨p2,p2,p89,p1160404151,trivial⟩ (by decide +kernel)
private theorem p436413192521 : Nat.Prime 436413192521 :=
  prime_by_cert 436413192521 3 [2,2,2,5,31,16453,21391]
    ⟨p2,p2,p2,p5,p31,p16453,p21391,trivial⟩ (by decide +kernel)
private theorem p698996269921 : Nat.Prime 698996269921 :=
  prime_by_cert 698996269921 7 [2,2,2,2,2,3,5,13,112018633]
    ⟨p2,p2,p2,p2,p2,p3,p5,p13,p112018633,trivial⟩ (by decide +kernel)
private theorem p847756984471 : Nat.Prime 847756984471 :=
  prime_by_cert 847756984471 3 [2,3,5,11,11,11,17,173,7219]
    ⟨p2,p3,p5,p11,p11,p11,p17,p173,p7219,trivial⟩ (by decide +kernel)
private theorem p1160309936827 : Nat.Prime 1160309936827 :=
  prime_by_cert 1160309936827 2 [2,3,3,64461663157]
    ⟨p2,p3,p3,p64461663157,trivial⟩ (by decide +kernel)
private theorem p1540896202903 : Nat.Prime 1540896202903 :=
  prime_by_cert 1540896202903 5 [2,3,7,4211,8712421]
    ⟨p2,p3,p7,p4211,p8712421,trivial⟩ (by decide +kernel)
private theorem p2219891502833 : Nat.Prime 2219891502833 :=
  prime_by_cert 2219891502833 3 [2,2,2,2,9281,14949167]
    ⟨p2,p2,p2,p2,p9281,p14949167,trivial⟩ (by decide +kernel)
private theorem p3302411098457 : Nat.Prime 3302411098457 :=
  prime_by_cert 3302411098457 3 [2,2,2,241,1712868827]
    ⟨p2,p2,p2,p241,p1712868827,trivial⟩ (by decide +kernel)
private theorem p5725565331293 : Nat.Prime 5725565331293 :=
  prime_by_cert 5725565331293 2 [2,2,144629,9896987]
    ⟨p2,p2,p144629,p9896987,trivial⟩ (by decide +kernel)
private theorem p6977678872909 : Nat.Prime 6977678872909 :=
  prime_by_cert 6977678872909 6 [2,2,3,37,20509,766273]
    ⟨p2,p2,p3,p37,p20509,p766273,trivial⟩ (by decide +kernel)
private theorem p9215987094547 : Nat.Prime 9215987094547 :=
  prime_by_cert 9215987094547 2 [2,3,59,7621,3416069]
    ⟨p2,p3,p59,p7621,p3416069,trivial⟩ (by decide +kernel)
private theorem p18329354085883 : Nat.Prime 18329354085883 :=
  prime_by_cert 18329354085883 2 [2,3,7,436413192521]
    ⟨p2,p3,p7,p436413192521,trivial⟩ (by decide +kernel)
private theorem p18576475598113 : Nat.Prime 18576475598113 :=
  prime_by_cert 18576475598113 5 [2,2,2,2,2,3,677,285827111]
    ⟨p2,p2,p2,p2,p2,p3,p677,p285827111,trivial⟩ (by decide +kernel)
private theorem p20913227199103 : Nat.Prime 20913227199103 :=
  prime_by_cert 20913227199103 5 [2,3,7,71,7013154661]
    ⟨p2,p3,p7,p71,p7013154661,trivial⟩ (by decide +kernel)
private theorem p47327771904073 : Nat.Prime 47327771904073 :=
  prime_by_cert 47327771904073 7 [2,2,2,3,11,7829,22898437]
    ⟨p2,p2,p2,p3,p11,p7829,p22898437,trivial⟩ (by decide +kernel)
private theorem p57763295341783 : Nat.Prime 57763295341783 :=
  prime_by_cert 57763295341783 3 [2,3,59,235673,692371]
    ⟨p2,p3,p59,p235673,p692371,trivial⟩ (by decide +kernel)
private theorem p112225556797999 : Nat.Prime 112225556797999 :=
  prime_by_cert 112225556797999 3 [2,3,7,59,233,194372377]
    ⟨p2,p3,p7,p59,p233,p194372377,trivial⟩ (by decide +kernel)
private theorem p156691901394377 : Nat.Prime 156691901394377 :=
  prime_by_cert 156691901394377 3 [2,2,2,197,99423795301]
    ⟨p2,p2,p2,p197,p99423795301,trivial⟩ (by decide +kernel)
private theorem p394477596097157 : Nat.Prime 394477596097157 :=
  prime_by_cert 394477596097157 3 [2,2,11,13,617,4133,270443]
    ⟨p2,p2,p11,p13,p617,p4133,p270443,trivial⟩ (by decide +kernel)
private theorem p480820925738077 : Nat.Prime 480820925738077 :=
  prime_by_cert 480820925738077 2 [2,2,3,7,11,719,723739871]
    ⟨p2,p2,p3,p7,p11,p719,p723739871,trivial⟩ (by decide +kernel)
private theorem p688742834365043 : Nat.Prime 688742834365043 :=
  prime_by_cert 688742834365043 2 [2,19,283,64045270073]
    ⟨p2,p19,p283,p64045270073,trivial⟩ (by decide +kernel)
private theorem p770320533991439 : Nat.Prime 770320533991439 :=
  prime_by_cert 770320533991439 7 [2,10639,36202675721]
    ⟨p2,p10639,p36202675721,trivial⟩ (by decide +kernel)
private theorem p1331009361949753 : Nat.Prime 1331009361949753 :=
  prime_by_cert 1331009361949753 7 [2,2,2,3,3,3,1298191,4746667]
    ⟨p2,p2,p2,p3,p3,p3,p1298191,p4746667,trivial⟩ (by decide +kernel)
private theorem p1759617992244769 : Nat.Prime 1759617992244769 :=
  prime_by_cert 1759617992244769 7 [2,2,2,2,2,3,18329354085883]
    ⟨p2,p2,p2,p2,p2,p3,p18329354085883,trivial⟩ (by decide +kernel)
private theorem p3313078450585201 : Nat.Prime 3313078450585201 :=
  prime_by_cert 3313078450585201 23 [2,2,2,2,3,3,5,5,11,11,19,19,139,151573]
    ⟨p2,p2,p2,p2,p3,p3,p5,p5,p11,p11,p19,p19,p139,p151573,trivial⟩ (by decide +kernel)
private theorem p4132457006190259 : Nat.Prime 4132457006190259 :=
  prime_by_cert 4132457006190259 2 [2,3,688742834365043]
    ⟨p2,p3,p688742834365043,trivial⟩ (by decide +kernel)
private theorem p11376795596312033 : Nat.Prime 11376795596312033 :=
  prime_by_cert 11376795596312033 3 [2,2,2,2,2,17,20913227199103]
    ⟨p2,p2,p2,p2,p2,p17,p20913227199103,trivial⟩ (by decide +kernel)
private theorem p20025927986670631 : Nat.Prime 20025927986670631 :=
  prime_by_cert 20025927986670631 11 [2,3,3,5,19,53,61,17431,207811]
    ⟨p2,p3,p3,p5,p19,p53,p61,p17431,p207811,trivial⟩ (by decide +kernel)
private theorem p28019680499050733 : Nat.Prime 28019680499050733 :=
  prime_by_cert 28019680499050733 2 [2,2,19,67,13469,408544559]
    ⟨p2,p2,p19,p67,p13469,p408544559,trivial⟩ (by decide +kernel)
private theorem p6341446662097323071 : Nat.Prime 6341446662097323071 :=
  prime_by_cert 6341446662097323071 11 [2,5,7,379,653,366047894123]
    ⟨p2,p5,p7,p379,p653,p366047894123,trivial⟩ (by decide +kernel)
private theorem p1122233333334445888858853 : Nat.Prime 1122233333334445888858853 :=
  prime_by_cert 1122233333334445888858853 2 [2,2,11,3631,1183066607,5937382699]
    ⟨p2,p2,p11,p3631,p1183066607,p5937382699,trivial⟩ (by decide +kernel)
private theorem p111111111133333333344445656653 : Nat.Prime 111111111133333333344445656653 :=
  prime_by_cert 111111111133333333344445656653 2 [2,2,7,61,10258439,6341446662097323071]
    ⟨p2,p2,p7,p61,p10258439,p6341446662097323071,trivial⟩ (by decide +kernel)
private theorem p254625156166583497043669327869840387 : Nat.Prime 254625156166583497043669327869840387 :=
  prime_by_cert 254625156166583497043669327869840387 2 [2,3,28603,192853,675841,1235167,9215987094547]
    ⟨p2,p3,p28603,p192853,p675841,p1235167,p9215987094547,trivial⟩ (by decide +kernel)
private theorem p1195143430025333922587328136968986849 : Nat.Prime 1195143430025333922587328136968986849 :=
  prime_by_cert 1195143430025333922587328136968986849 3 [2,2,2,2,2,43,320339,1540896202903,1759617992244769]
    ⟨p2,p2,p2,p2,p2,p43,p320339,p1540896202903,p1759617992244769,trivial⟩ (by decide +kernel)
private theorem p5480362321190301477923955054667003409 : Nat.Prime 5480362321190301477923955054667003409 :=
  prime_by_cert 5480362321190301477923955054667003409 3 [2,2,2,2,283,353,71887,61916487859,770320533991439]
    ⟨p2,p2,p2,p2,p283,p353,p71887,p61916487859,p770320533991439,trivial⟩ (by decide +kernel)
private theorem p110124439176781400689553740579759102625714149 : Nat.Prime 110124439176781400689553740579759102625714149 :=
  prime_by_cert 110124439176781400689553740579759102625714149 10 [2,2,3,3,3,67,2777,5480362321190301477923955054667003409]
    ⟨p2,p2,p3,p3,p3,p67,p2777,p5480362321190301477923955054667003409,trivial⟩ (by decide +kernel)
private theorem p2222222222222223333333333345555577777898888887 : Nat.Prime 2222222222222223333333333345555577777898888887 :=
  prime_by_cert 2222222222222223333333333345555577777898888887 3 [2,3,3,11,73,197,653,1195143430025333922587328136968986849]
    ⟨p2,p3,p3,p11,p73,p197,p653,p1195143430025333922587328136968986849,trivial⟩ (by decide +kernel)
private theorem p2730507061373180024900249032716754863401218907369061853647547 : Nat.Prime 2730507061373180024900249032716754863401218907369061853647547 :=
  prime_by_cert 2730507061373180024900249032716754863401218907369061853647547 2 [2,3,4132457006190259,110124439176781400689553740579759102625714149]
    ⟨p2,p3,p4132457006190259,p110124439176781400689553740579759102625714149,trivial⟩ (by decide +kernel)
private theorem p222334455555555555666666666666666666677777777777777778888889888898899 : Nat.Prime 222334455555555555666666666666666666677777777777777778888889888898899 :=
  prime_by_cert 222334455555555555666666666666666666677777777777777778888889888898899 11 [2,3,3,7,449,3037,253776343,20025927986670631,254625156166583497043669327869840387]
    ⟨p2,p3,p3,p7,p449,p3037,p253776343,p20025927986670631,p254625156166583497043669327869840387,trivial⟩ (by decide +kernel)
private theorem p11111111111111111111122223333334444444444444444444444444444444444455555555555777777778778889 : Nat.Prime 11111111111111111111122223333334444444444444444444444444444444444455555555555777777778778889 :=
  prime_by_cert 11111111111111111111122223333334444444444444444444444444444444444455555555555777777778778889 3 [2,2,2,37,313,1321,3583,152558261,60826493701,2730507061373180024900249032716754863401218907369061853647547]
    ⟨p2,p2,p2,p37,p313,p1321,p3583,p152558261,p60826493701,p2730507061373180024900249032716754863401218907369061853647547,trivial⟩ (by decide +kernel)
def initialPowers (n r : ℕ) :=
  (List.range r).map fun j=>powerSum (Nat.digits 10 n) (j+1)

theorem digitalRun10 : Nat.Prime 222222668669 ∧ factorsPrime (initialPowers 222222668669 10) ∧
    ¬ (powerSum (Nat.digits 10 222222668669) 11).Prime := by
  have h : initialPowers 222222668669 10 = [53,313,2153,15937,123113,980593,8000633,66543937,561952073,4802397073] := by decide +kernel
  have v : powerSum (Nat.digits 10 222222668669) 11 = 41422194713 := by decide +kernel
  rw [h,v]; refine ⟨p222222668669,⟨p53,p313,p2153,p15937,p123113,p980593,p8000633,p66543937,p561952073,p4802397073,trivial⟩,?_⟩
  intro prime
  have div : 17 ∣ 41422194713 := ⟨2436599689,by decide +kernel⟩
  have e := (Nat.dvd_prime_two_le prime (show 2≤17 by decide)).mp div
  exact (by decide : 17≠41422194713) e

theorem digitalRun12 : Nat.Prime 112225556797999 ∧ factorsPrime (initialPowers 112225556797999 12) ∧
    ¬ (powerSum (Nat.digits 10 112225556797999) 13).Prime := by
  have h : initialPowers 112225556797999 12 = [79,547,4219,34267,287059,2454787,21293659,186568747,1646327779,14601854227,129988179499,1160309936827] := by decide +kernel
  have v : powerSum (Nat.digits 10 112225556797999) 13 = 10377964162099 := by decide +kernel
  rw [h,v]; refine ⟨p112225556797999,⟨p79,p547,p4219,p34267,p287059,p2454787,p21293659,p186568747,p1646327779,p14601854227,p129988179499,p1160309936827,trivial⟩,?_⟩
  intro prime
  have div : 137 ∣ 10377964162099 := ⟨75751563227,by decide +kernel⟩
  have e := (Nat.dvd_prime_two_le prime (show 2≤137 by decide)).mp div
  exact (by decide : 137≠10377964162099) e

theorem digitalRun13 : Nat.Prime 1122233333334445888858853 ∧ factorsPrime (initialPowers 1122233333334445888858853 13) ∧
    ¬ (powerSum (Nat.digits 10 1122233333334445888858853) 14).Prime := by
  have h : initialPowers 1122233333334445888858853 13 = [107,593,3881,27917,211097,1638053,12884321,102085037,812111177,6475369013,51700098161,413103877757,3302411098457] := by decide +kernel
  have v : powerSum (Nat.digits 10 1122233333334445888858853) 14 = 26407433232773 := by decide +kernel
  rw [h,v]; refine ⟨p1122233333334445888858853,⟨p107,p593,p3881,p27917,p211097,p1638053,p12884321,p102085037,p812111177,p6475369013,p51700098161,p413103877757,p3302411098457,trivial⟩,?_⟩
  intro prime
  have div : 67 ∣ 26407433232773 := ⟨394140794519,by decide +kernel⟩
  have e := (Nat.dvd_prime_two_le prime (show 2≤67 by decide)).mp div
  exact (by decide : 67≠26407433232773) e

theorem digitalRun14 : Nat.Prime 111111111133333333344445656653 ∧ factorsPrime (initialPowers 111111111133333333344445656653 14) ∧
    ¬ (powerSum (Nat.digits 10 111111111133333333344445656653) 15).Prime := by
  have h : initialPowers 111111111133333333344445656653 14 = [89,347,1559,7607,39239,210527,1161599,6538487,37337879,215480207,1253424239,7335192167,43128570119,254524610687] := by decide +kernel
  have v : powerSum (Nat.digits 10 111111111133333333344445656653) 15 = 1506546144479 := by decide +kernel
  rw [h,v]; refine ⟨p111111111133333333344445656653,⟨p89,p347,p1559,p7607,p39239,p210527,p1161599,p6538487,p37337879,p215480207,p1253424239,p7335192167,p43128570119,p254524610687,trivial⟩,?_⟩
  intro prime
  have div : 19 ∣ 1506546144479 := ⟨79291902341,by decide +kernel⟩
  have e := (Nat.dvd_prime_two_le prime (show 2≤19 by decide)).mp div
  exact (by decide : 19≠1506546144479) e

theorem digitalRun15 : Nat.Prime 2222222222222223333333333345555577777898888887 ∧ factorsPrime (initialPowers 2222222222222223333333333345555577777898888887 15) ∧
    ¬ (powerSum (Nat.digits 10 2222222222222223333333333345555577777898888887) 16).Prime := by
  have h : initialPowers 2222222222222223333333333345555577777898888887 15 = [199,1123,7477,54151,409069,3163543,24837277,197170711,1579318189,12748370263,103624876477,847756984471,6977678872909,57763295341783,480820925738077] := by decide +kernel
  have v : powerSum (Nat.digits 10 2222222222222223333333333345555577777898888887) 16 = 4023510318161431 := by decide +kernel
  rw [h,v]; refine ⟨p2222222222222223333333333345555577777898888887,⟨p199,p1123,p7477,p54151,p409069,p3163543,p24837277,p197170711,p1579318189,p12748370263,p103624876477,p847756984471,p6977678872909,p57763295341783,p480820925738077,trivial⟩,?_⟩
  intro prime
  have div : 47 ∣ 4023510318161431 := ⟨85606602514073,by decide +kernel⟩
  have e := (Nat.dvd_prime_two_le prime (show 2≤47 by decide)).mp div
  exact (by decide : 47≠4023510318161431) e

theorem digitalRun16 : Nat.Prime 222334455555555555666666666666666666677777777777777778888889888898899 ∧ factorsPrime (initialPowers 222334455555555555666666666666666666677777777777777778888889888898899 16) ∧
    ¬ (powerSum (Nat.digits 10 222334455555555555666666666666666666677777777777777778888889888898899) 17).Prime := by
  have h : initialPowers 222334455555555555666666666666666666677777777777777778888889888898899 16 = [433,2897,20233,146033,1083073,8222057,63690073,502104833,4019478193,32610141017,267679683913,2219891502833,18576475598113,156691901394377,1331009361949753,11376795596312033] := by decide +kernel
  have v : powerSum (Nat.digits 10 222334455555555555666666666666666666677777777777777778888889888898899) 17 = 97782446268530833 := by decide +kernel
  rw [h,v]; refine ⟨p222334455555555555666666666666666666677777777777777778888889888898899,⟨p433,p2897,p20233,p146033,p1083073,p8222057,p63690073,p502104833,p4019478193,p32610141017,p267679683913,p2219891502833,p18576475598113,p156691901394377,p1331009361949753,p11376795596312033,trivial⟩,?_⟩
  intro prime
  have div : 1549 ∣ 97782446268530833 := ⟨63126175770517,by decide +kernel⟩
  have e := (Nat.dvd_prime_two_le prime (show 2≤1549 by decide)).mp div
  exact (by decide : 1549≠97782446268530833) e

theorem digitalRun17 : Nat.Prime 11111111111111111111122223333334444444444444444444444444444444444455555555555777777778778889 ∧ factorsPrime (initialPowers 11111111111111111111122223333334444444444444444444444444444444444455555555555777777778778889 17) ∧
    ¬ (powerSum (Nat.digits 10 11111111111111111111122223333334444444444444444444444444444444444455555555555777777778778889) 18).Prime := by
  have h : initialPowers 11111111111111111111122223333334444444444444444444444444444444444455555555555777777778778889 17 = [353,1753,10037,63361,430013,3076393,22853477,174434641,1358607053,10750984633,86199046517,698996269921,5725565331293,47327771904073,394477596097157,3313078450585201,28019680499050733] := by decide +kernel
  have v : powerSum (Nat.digits 10 11111111111111111111122223333334444444444444444444444444444444444455555555555777777778778889) 18 = 238480734491210713 := by decide +kernel
  rw [h,v]; refine ⟨p11111111111111111111122223333334444444444444444444444444444444444455555555555777777778778889,⟨p353,p1753,p10037,p63361,p430013,p3076393,p22853477,p174434641,p1358607053,p10750984633,p86199046517,p698996269921,p5725565331293,p47327771904073,p394477596097157,p3313078450585201,p28019680499050733,trivial⟩,?_⟩
  intro prime
  have div : 29 ∣ 238480734491210713 := ⟨8223473603145197,by decide +kernel⟩
  have e := (Nat.dvd_prime_two_le prime (show 2≤29 by decide)).mp div
  exact (by decide : 29≠238480734491210713) e

end DigitalPrimeRuns
#print axioms DigitalPrimeRuns.digitalRun17
