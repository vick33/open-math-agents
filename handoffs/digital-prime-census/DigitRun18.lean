import DigitPratt
import DigitRunObstruction
namespace DigitalPrimeRunEighteen
open DigitalPrimeRuns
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
private theorem p73 : Nat.Prime 73 := by decide +kernel
private theorem p79 : Nat.Prime 79 := by decide +kernel
private theorem p83 : Nat.Prime 83 := by decide +kernel
private theorem p89 : Nat.Prime 89 := by decide +kernel
private theorem p97 : Nat.Prime 97 := by decide +kernel
private theorem p101 : Nat.Prime 101 := by decide +kernel
private theorem p107 : Nat.Prime 107 := by decide +kernel
private theorem p113 : Nat.Prime 113 := by decide +kernel
private theorem p127 : Nat.Prime 127 := by decide +kernel
private theorem p149 : Nat.Prime 149 := by decide +kernel
private theorem p151 : Nat.Prime 151 := by decide +kernel
private theorem p163 : Nat.Prime 163 := by decide +kernel
private theorem p173 : Nat.Prime 173 := by decide +kernel
private theorem p179 : Nat.Prime 179 := by decide +kernel
private theorem p191 : Nat.Prime 191 := by decide +kernel
private theorem p227 : Nat.Prime 227 := by decide +kernel
private theorem p251 : Nat.Prime 251 := by decide +kernel
private theorem p257 : Nat.Prime 257 :=
  prime_by_cert 257 3 [2,2,2,2,2,2,2,2]
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,trivial⟩ (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  prime_by_cert 311 17 [2,5,31]
    ⟨p2,p5,p31,trivial⟩ (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  prime_by_cert 317 2 [2,2,79]
    ⟨p2,p2,p79,trivial⟩ (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  prime_by_cert 347 2 [2,173]
    ⟨p2,p173,trivial⟩ (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  prime_by_cert 373 2 [2,2,3,31]
    ⟨p2,p2,p3,p31,trivial⟩ (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  prime_by_cert 383 5 [2,191]
    ⟨p2,p191,trivial⟩ (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  prime_by_cert 397 5 [2,2,3,3,11]
    ⟨p2,p2,p3,p3,p11,trivial⟩ (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  prime_by_cert 401 3 [2,2,2,2,5,5]
    ⟨p2,p2,p2,p2,p5,p5,trivial⟩ (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  prime_by_cert 431 7 [2,5,43]
    ⟨p2,p5,p43,trivial⟩ (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  prime_by_cert 577 5 [2,2,2,2,2,2,3,3]
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,trivial⟩ (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  prime_by_cert 653 2 [2,2,163]
    ⟨p2,p2,p163,trivial⟩ (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  prime_by_cert 677 2 [2,2,13,13]
    ⟨p2,p2,p13,p13,trivial⟩ (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  prime_by_cert 739 3 [2,3,3,41]
    ⟨p2,p3,p3,p41,trivial⟩ (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  prime_by_cert 761 6 [2,2,2,5,19]
    ⟨p2,p2,p2,p5,p19,trivial⟩ (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  prime_by_cert 863 5 [2,431]
    ⟨p2,p431,trivial⟩ (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  prime_by_cert 919 7 [2,3,3,3,17]
    ⟨p2,p3,p3,p3,p17,trivial⟩ (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  prime_by_cert 977 3 [2,2,2,2,61]
    ⟨p2,p2,p2,p2,p61,trivial⟩ (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  prime_by_cert 1033 5 [2,2,2,3,43]
    ⟨p2,p2,p2,p3,p43,trivial⟩ (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  prime_by_cert 1063 3 [2,3,3,59]
    ⟨p2,p3,p3,p59,trivial⟩ (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  prime_by_cert 1213 2 [2,2,3,101]
    ⟨p2,p2,p3,p101,trivial⟩ (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  prime_by_cert 1223 5 [2,13,47]
    ⟨p2,p13,p47,trivial⟩ (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  prime_by_cert 1259 2 [2,17,37]
    ⟨p2,p17,p37,trivial⟩ (by decide +kernel)
private theorem p1277 : Nat.Prime 1277 :=
  prime_by_cert 1277 2 [2,2,11,29]
    ⟨p2,p2,p11,p29,trivial⟩ (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  prime_by_cert 1307 2 [2,653]
    ⟨p2,p653,trivial⟩ (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  prime_by_cert 1361 3 [2,2,2,2,5,17]
    ⟨p2,p2,p2,p2,p5,p17,trivial⟩ (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  prime_by_cert 1583 5 [2,7,113]
    ⟨p2,p7,p113,trivial⟩ (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  prime_by_cert 1867 2 [2,3,311]
    ⟨p2,p3,p311,trivial⟩ (by decide +kernel)
private theorem p1871 : Nat.Prime 1871 :=
  prime_by_cert 1871 14 [2,5,11,17]
    ⟨p2,p5,p11,p17,trivial⟩ (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 :=
  prime_by_cert 2011 3 [2,3,5,67]
    ⟨p2,p3,p5,p67,trivial⟩ (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  prime_by_cert 2069 2 [2,2,11,47]
    ⟨p2,p2,p11,p47,trivial⟩ (by decide +kernel)
private theorem p2083 : Nat.Prime 2083 :=
  prime_by_cert 2083 2 [2,3,347]
    ⟨p2,p3,p347,trivial⟩ (by decide +kernel)
private theorem p2213 : Nat.Prime 2213 :=
  prime_by_cert 2213 2 [2,2,7,79]
    ⟨p2,p2,p7,p79,trivial⟩ (by decide +kernel)
private theorem p2309 : Nat.Prime 2309 :=
  prime_by_cert 2309 2 [2,2,577]
    ⟨p2,p2,p577,trivial⟩ (by decide +kernel)
private theorem p3257 : Nat.Prime 3257 :=
  prime_by_cert 3257 3 [2,2,2,11,37]
    ⟨p2,p2,p2,p11,p37,trivial⟩ (by decide +kernel)
private theorem p3677 : Nat.Prime 3677 :=
  prime_by_cert 3677 2 [2,2,919]
    ⟨p2,p2,p919,trivial⟩ (by decide +kernel)
private theorem p3719 : Nat.Prime 3719 :=
  prime_by_cert 3719 7 [2,11,13,13]
    ⟨p2,p11,p13,p13,trivial⟩ (by decide +kernel)
private theorem p4201 : Nat.Prime 4201 :=
  prime_by_cert 4201 11 [2,2,2,3,5,5,7]
    ⟨p2,p2,p2,p3,p5,p5,p7,trivial⟩ (by decide +kernel)
private theorem p4447 : Nat.Prime 4447 :=
  prime_by_cert 4447 3 [2,3,3,13,19]
    ⟨p2,p3,p3,p13,p19,trivial⟩ (by decide +kernel)
private theorem p5179 : Nat.Prime 5179 :=
  prime_by_cert 5179 2 [2,3,863]
    ⟨p2,p3,p863,trivial⟩ (by decide +kernel)
private theorem p5407 : Nat.Prime 5407 :=
  prime_by_cert 5407 3 [2,3,17,53]
    ⟨p2,p3,p17,p53,trivial⟩ (by decide +kernel)
private theorem p5903 : Nat.Prime 5903 :=
  prime_by_cert 5903 5 [2,13,227]
    ⟨p2,p13,p227,trivial⟩ (by decide +kernel)
private theorem p6113 : Nat.Prime 6113 :=
  prime_by_cert 6113 3 [2,2,2,2,2,191]
    ⟨p2,p2,p2,p2,p2,p191,trivial⟩ (by decide +kernel)
private theorem p6337 : Nat.Prime 6337 :=
  prime_by_cert 6337 10 [2,2,2,2,2,2,3,3,11]
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p11,trivial⟩ (by decide +kernel)
private theorem p6379 : Nat.Prime 6379 :=
  prime_by_cert 6379 2 [2,3,1063]
    ⟨p2,p3,p1063,trivial⟩ (by decide +kernel)
private theorem p8167 : Nat.Prime 8167 :=
  prime_by_cert 8167 3 [2,3,1361]
    ⟨p2,p3,p1361,trivial⟩ (by decide +kernel)
private theorem p8297 : Nat.Prime 8297 :=
  prime_by_cert 8297 3 [2,2,2,17,61]
    ⟨p2,p2,p2,p17,p61,trivial⟩ (by decide +kernel)
private theorem p8761 : Nat.Prime 8761 :=
  prime_by_cert 8761 23 [2,2,2,3,5,73]
    ⟨p2,p2,p2,p3,p5,p73,trivial⟩ (by decide +kernel)
private theorem p9397 : Nat.Prime 9397 :=
  prime_by_cert 9397 2 [2,2,3,3,3,3,29]
    ⟨p2,p2,p3,p3,p3,p3,p29,trivial⟩ (by decide +kernel)
private theorem p10093 : Nat.Prime 10093 :=
  prime_by_cert 10093 2 [2,2,3,29,29]
    ⟨p2,p2,p3,p29,p29,trivial⟩ (by decide +kernel)
private theorem p10457 : Nat.Prime 10457 :=
  prime_by_cert 10457 3 [2,2,2,1307]
    ⟨p2,p2,p2,p1307,trivial⟩ (by decide +kernel)
private theorem p10729 : Nat.Prime 10729 :=
  prime_by_cert 10729 7 [2,2,2,3,3,149]
    ⟨p2,p2,p2,p3,p3,p149,trivial⟩ (by decide +kernel)
private theorem p11807 : Nat.Prime 11807 :=
  prime_by_cert 11807 5 [2,5903]
    ⟨p2,p5903,trivial⟩ (by decide +kernel)
private theorem p13679 : Nat.Prime 13679 :=
  prime_by_cert 13679 7 [2,7,977]
    ⟨p2,p7,p977,trivial⟩ (by decide +kernel)
private theorem p19541 : Nat.Prime 19541 :=
  prime_by_cert 19541 2 [2,2,5,977]
    ⟨p2,p2,p5,p977,trivial⟩ (by decide +kernel)
private theorem p20717 : Nat.Prime 20717 :=
  prime_by_cert 20717 2 [2,2,5179]
    ⟨p2,p2,p5179,trivial⟩ (by decide +kernel)
private theorem p21839 : Nat.Prime 21839 :=
  prime_by_cert 21839 11 [2,61,179]
    ⟨p2,p61,p179,trivial⟩ (by decide +kernel)
private theorem p29753 : Nat.Prime 29753 :=
  prime_by_cert 29753 3 [2,2,2,3719]
    ⟨p2,p2,p2,p3719,trivial⟩ (by decide +kernel)
private theorem p30983 : Nat.Prime 30983 :=
  prime_by_cert 30983 5 [2,7,2213]
    ⟨p2,p7,p2213,trivial⟩ (by decide +kernel)
private theorem p31799 : Nat.Prime 31799 :=
  prime_by_cert 31799 11 [2,13,1223]
    ⟨p2,p13,p1223,trivial⟩ (by decide +kernel)
private theorem p36529 : Nat.Prime 36529 :=
  prime_by_cert 36529 7 [2,2,2,2,3,761]
    ⟨p2,p2,p2,p2,p3,p761,trivial⟩ (by decide +kernel)
private theorem p37189 : Nat.Prime 37189 :=
  prime_by_cert 37189 2 [2,2,3,3,1033]
    ⟨p2,p2,p3,p3,p1033,trivial⟩ (by decide +kernel)
private theorem p39157 : Nat.Prime 39157 :=
  prime_by_cert 39157 6 [2,2,3,13,251]
    ⟨p2,p2,p3,p13,p251,trivial⟩ (by decide +kernel)
private theorem p50053 : Nat.Prime 50053 :=
  prime_by_cert 50053 2 [2,2,3,43,97]
    ⟨p2,p2,p3,p43,p97,trivial⟩ (by decide +kernel)
private theorem p70843 : Nat.Prime 70843 :=
  prime_by_cert 70843 2 [2,3,11807]
    ⟨p2,p3,p11807,trivial⟩ (by decide +kernel)
private theorem p97711 : Nat.Prime 97711 :=
  prime_by_cert 97711 11 [2,3,5,3257]
    ⟨p2,p3,p5,p3257,trivial⟩ (by decide +kernel)
private theorem p146117 : Nat.Prime 146117 :=
  prime_by_cert 146117 2 [2,2,36529]
    ⟨p2,p2,p36529,trivial⟩ (by decide +kernel)
private theorem p204059 : Nat.Prime 204059 :=
  prime_by_cert 204059 2 [2,257,397]
    ⟨p2,p257,p397,trivial⟩ (by decide +kernel)
private theorem p235747 : Nat.Prime 235747 :=
  prime_by_cert 235747 20 [2,3,3,7,1871]
    ⟨p2,p3,p3,p7,p1871,trivial⟩ (by decide +kernel)
private theorem p290039 : Nat.Prime 290039 :=
  prime_by_cert 290039 7 [2,7,20717]
    ⟨p2,p7,p20717,trivial⟩ (by decide +kernel)
private theorem p416543 : Nat.Prime 416543 :=
  prime_by_cert 416543 5 [2,7,29753]
    ⟨p2,p7,p29753,trivial⟩ (by decide +kernel)
private theorem p425059 : Nat.Prime 425059 :=
  prime_by_cert 425059 2 [2,3,70843]
    ⟨p2,p3,p70843,trivial⟩ (by decide +kernel)
private theorem p580079 : Nat.Prime 580079 :=
  prime_by_cert 580079 11 [2,290039]
    ⟨p2,p290039,trivial⟩ (by decide +kernel)
private theorem p995641 : Nat.Prime 995641 :=
  prime_by_cert 995641 7 [2,2,2,3,5,8297]
    ⟨p2,p2,p2,p3,p5,p8297,trivial⟩ (by decide +kernel)
private theorem p1014877 : Nat.Prime 1014877 :=
  prime_by_cert 1014877 2 [2,2,3,3,3,9397]
    ⟨p2,p2,p3,p3,p3,p9397,trivial⟩ (by decide +kernel)
private theorem p1801223 : Nat.Prime 1801223 :=
  prime_by_cert 1801223 5 [2,23,39157]
    ⟨p2,p23,p39157,trivial⟩ (by decide +kernel)
private theorem p2697043 : Nat.Prime 2697043 :=
  prime_by_cert 2697043 2 [2,3,107,4201]
    ⟨p2,p3,p107,p4201,trivial⟩ (by decide +kernel)
private theorem p9351299 : Nat.Prime 9351299 :=
  prime_by_cert 9351299 2 [2,11,425059]
    ⟨p2,p11,p425059,trivial⟩ (by decide +kernel)
private theorem p13091849 : Nat.Prime 13091849 :=
  prime_by_cert 13091849 3 [2,2,2,7,11,53,401]
    ⟨p2,p2,p2,p7,p11,p53,p401,trivial⟩ (by decide +kernel)
private theorem p14118427 : Nat.Prime 14118427 :=
  prime_by_cert 14118427 5 [2,3,3,7,89,1259]
    ⟨p2,p3,p3,p7,p89,p1259,trivial⟩ (by decide +kernel)
private theorem p26183699 : Nat.Prime 26183699 :=
  prime_by_cert 26183699 2 [2,13091849]
    ⟨p2,p13091849,trivial⟩ (by decide +kernel)
private theorem p32841271 : Nat.Prime 32841271 :=
  prime_by_cert 32841271 7 [2,3,3,5,7,7,11,677]
    ⟨p2,p3,p3,p5,p7,p7,p11,p677,trivial⟩ (by decide +kernel)
private theorem p38254807 : Nat.Prime 38254807 :=
  prime_by_cert 38254807 3 [2,3,3,31,179,383]
    ⟨p2,p3,p3,p31,p179,p383,trivial⟩ (by decide +kernel)
private theorem p61625819 : Nat.Prime 61625819 :=
  prime_by_cert 61625819 2 [2,151,204059]
    ⟨p2,p151,p204059,trivial⟩ (by decide +kernel)
private theorem p113081999 : Nat.Prime 113081999 :=
  prime_by_cert 113081999 7 [2,5407,10457]
    ⟨p2,p5407,p10457,trivial⟩ (by decide +kernel)
private theorem p922388707 : Nat.Prime 922388707 :=
  prime_by_cert 922388707 2 [2,3,3,19,2697043]
    ⟨p2,p3,p3,p19,p2697043,trivial⟩ (by decide +kernel)
private theorem p1025408429 : Nat.Prime 1025408429 :=
  prime_by_cert 1025408429 2 [2,2,11,2309,10093]
    ⟨p2,p2,p11,p2309,p10093,trivial⟩ (by decide +kernel)
private theorem p1232516381 : Nat.Prime 1232516381 :=
  prime_by_cert 1232516381 2 [2,2,5,61625819]
    ⟨p2,p2,p5,p61625819,trivial⟩ (by decide +kernel)
private theorem p7403283137 : Nat.Prime 7403283137 :=
  prime_by_cert 7403283137 3 [2,2,2,2,2,2,127,149,6113]
    ⟨p2,p2,p2,p2,p2,p2,p127,p149,p6113,trivial⟩ (by decide +kernel)
private theorem p7639873463 : Nat.Prime 7639873463 :=
  prime_by_cert 7639873463 5 [2,13,2011,146117]
    ⟨p2,p13,p2011,p146117,trivial⟩ (by decide +kernel)
private theorem p33203613577 : Nat.Prime 33203613577 :=
  prime_by_cert 33203613577 10 [2,2,2,3,7,6379,30983]
    ⟨p2,p2,p2,p3,p7,p6379,p30983,trivial⟩ (by decide +kernel)
private theorem p36919015591 : Nat.Prime 36919015591 :=
  prime_by_cert 36919015591 6 [2,3,5,47,26183699]
    ⟨p2,p3,p5,p47,p26183699,trivial⟩ (by decide +kernel)
private theorem p64097249707 : Nat.Prime 64097249707 :=
  prime_by_cert 64097249707 2 [2,3,3,7,13679,37189]
    ⟨p2,p3,p3,p7,p13679,p37189,trivial⟩ (by decide +kernel)
private theorem p86237679379 : Nat.Prime 86237679379 :=
  prime_by_cert 86237679379 2 [2,3,29,53,9351299]
    ⟨p2,p3,p29,p53,p9351299,trivial⟩ (by decide +kernel)
private theorem p135897179399 : Nat.Prime 135897179399 :=
  prime_by_cert 135897179399 7 [2,2069,32841271]
    ⟨p2,p2069,p32841271,trivial⟩ (by decide +kernel)
private theorem p271794358799 : Nat.Prime 271794358799 :=
  prime_by_cert 271794358799 13 [2,135897179399]
    ⟨p2,p135897179399,trivial⟩ (by decide +kernel)
private theorem p299008913839 : Nat.Prime 299008913839 :=
  prime_by_cert 299008913839 3 [2,3,50053,995641]
    ⟨p2,p3,p50053,p995641,trivial⟩ (by decide +kernel)
private theorem p543588717599 : Nat.Prime 543588717599 :=
  prime_by_cert 543588717599 7 [2,271794358799]
    ⟨p2,p271794358799,trivial⟩ (by decide +kernel)
private theorem p949309982351 : Nat.Prime 949309982351 :=
  prime_by_cert 949309982351 11 [2,5,5,37,37,1583,8761]
    ⟨p2,p5,p5,p37,p37,p1583,p8761,trivial⟩ (by decide +kernel)
private theorem p4651795964467 : Nat.Prime 4651795964467 :=
  prime_by_cert 4651795964467 3 [2,3,3,7,36919015591]
    ⟨p2,p3,p3,p7,p36919015591,trivial⟩ (by decide +kernel)
private theorem p11113881491429 : Nat.Prime 11113881491429 :=
  prime_by_cert 11113881491429 2 [2,2,37,61,1213,1014877]
    ⟨p2,p2,p37,p61,p1213,p1014877,trivial⟩ (by decide +kernel)
private theorem p40110222584903 : Nat.Prime 40110222584903 :=
  prime_by_cert 40110222584903 5 [2,83,416543,580079]
    ⟨p2,p83,p416543,p580079,trivial⟩ (by decide +kernel)
private theorem p92988430880927 : Nat.Prime 92988430880927 :=
  prime_by_cert 92988430880927 5 [2,7,17,317,1232516381]
    ⟨p2,p7,p17,p317,p1232516381,trivial⟩ (by decide +kernel)
private theorem p348051538488187 : Nat.Prime 348051538488187 :=
  prime_by_cert 348051538488187 3 [2,3,3,13,19,41,19541,97711]
    ⟨p2,p3,p3,p13,p19,p41,p19541,p97711,trivial⟩ (by decide +kernel)
private theorem p1093605099668353 : Nat.Prime 1093605099668353 :=
  prime_by_cert 1093605099668353 10 [2,2,2,2,2,2,2,3,3,949309982351]
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p949309982351,trivial⟩ (by decide +kernel)
private theorem p3036297933591599 : Nat.Prime 3036297933591599 :=
  prime_by_cert 3036297933591599 17 [2,13,61,1867,1025408429]
    ⟨p2,p13,p61,p1867,p1025408429,trivial⟩ (by decide +kernel)
private theorem p10415042363095519 : Nat.Prime 10415042363095519 :=
  prime_by_cert 10415042363095519 7 [2,3,37,6337,7403283137]
    ⟨p2,p3,p37,p6337,p7403283137,trivial⟩ (by decide +kernel)
private theorem p26606632290481027 : Nat.Prime 26606632290481027 :=
  prime_by_cert 26606632290481027 2 [2,3,3,7,19,11113881491429]
    ⟨p2,p3,p3,p7,p19,p11113881491429,trivial⟩ (by decide +kernel)
private theorem p234031491329027543 : Nat.Prime 234031491329027543 :=
  prime_by_cert 234031491329027543 5 [2,107,1093605099668353]
    ⟨p2,p107,p1093605099668353,trivial⟩ (by decide +kernel)
private theorem p387389803049941883 : Nat.Prime 387389803049941883 :=
  prime_by_cert 387389803049941883 2 [2,2083,92988430880927]
    ⟨p2,p2083,p92988430880927,trivial⟩ (by decide +kernel)
private theorem p2065109637074209867 : Nat.Prime 2065109637074209867 :=
  prime_by_cert 2065109637074209867 5 [2,3,3,7,67,373,3677,8167,21839]
    ⟨p2,p3,p3,p7,p67,p373,p3677,p8167,p21839,trivial⟩ (by decide +kernel)
private theorem p15311038025857404359 : Nat.Prime 15311038025857404359 :=
  prime_by_cert 15311038025857404359 7 [2,11,113,251,739,33203613577]
    ⟨p2,p11,p113,p251,p739,p33203613577,trivial⟩ (by decide +kernel)
private theorem p2968180670968654707547 : Nat.Prime 2968180670968654707547 :=
  prime_by_cert 2968180670968654707547 2 [2,3,1277,387389803049941883]
    ⟨p2,p3,p1277,p387389803049941883,trivial⟩ (by decide +kernel)
private theorem p9952174716807312833351 : Nat.Prime 9952174716807312833351 :=
  prime_by_cert 9952174716807312833351 7 [2,5,5,13,15311038025857404359]
    ⟨p2,p5,p5,p13,p15311038025857404359,trivial⟩ (by decide +kernel)
private theorem p51976362415430659258921612123524166823671909961906420642015343806607157081 : Nat.Prime 51976362415430659258921612123524166823671909961906420642015343806607157081 :=
  prime_by_cert 51976362415430659258921612123524166823671909961906420642015343806607157081 14 [2,2,2,3,5,53,10729,86237679379,299008913839,2968180670968654707547,9952174716807312833351]
    ⟨p2,p2,p2,p3,p5,p53,p10729,p86237679379,p299008913839,p2968180670968654707547,p9952174716807312833351,trivial⟩ (by decide +kernel)
private theorem p4089084383946760825217881068981893252351916500523101924748631127953398261876433 : Nat.Prime 4089084383946760825217881068981893252351916500523101924748631127953398261876433 :=
  prime_by_cert 4089084383946760825217881068981893252351916500523101924748631127953398261876433 5 [2,2,2,2,3,11,149,51976362415430659258921612123524166823671909961906420642015343806607157081]
    ⟨p2,p2,p2,p2,p3,p11,p149,p51976362415430659258921612123524166823671909961906420642015343806607157081,trivial⟩ (by decide +kernel)
private theorem p1111111144444455555555555555555556666666666666666666667777777777777777777777777777888888888899998999999899 : Nat.Prime 1111111144444455555555555555555556666666666666666666667777777777777777777777777777888888888899998999999899 :=
  prime_by_cert 1111111144444455555555555555555556666666666666666666667777777777777777777777777777888888888899998999999899 2 [2,11,31,38254807,10415042363095519,4089084383946760825217881068981893252351916500523101924748631127953398261876433]
    ⟨p2,p11,p31,p38254807,p10415042363095519,p4089084383946760825217881068981893252351916500523101924748631127953398261876433,trivial⟩ (by decide +kernel)
def initialPowers (n r : ℕ) :=
  (List.range r).map fun j=>powerSum (Nat.digits 10 n) (j+1)

theorem digitalRun18 : Nat.Prime 1111111144444455555555555555555556666666666666666666667777777777777777777777777777888888888899998999999899 ∧ factorsPrime (initialPowers 1111111144444455555555555555555556666666666666666666667777777777777777777777777777888888888899998999999899 18) ∧
    ¬ (powerSum (Nat.digits 10 1111111144444455555555555555555556666666666666666666667777777777777777777777777777888888888899998999999899) 19).Prime := by
  have h : initialPowers 1111111144444455555555555555555556666666666666666666667777777777777777777777777777888888888899998999999899 18 = [653,4447,31799,235747,1801223,14118427,113081999,922388707,7639873463,64097249707,543588717599,4651795964467,40110222584903,348051538488187,3036297933591599,26606632290481027,234031491329027543,2065109637074209867] := by decide +kernel
  have v : powerSum (Nat.digits 10 1111111144444455555555555555555556666666666666666666667777777777777777777777777777888888888899998999999899) 19 = 18271932534224519999 := by decide +kernel
  rw [h,v]; refine ⟨p1111111144444455555555555555555556666666666666666666667777777777777777777777777777888888888899998999999899,⟨p653,p4447,p31799,p235747,p1801223,p14118427,p113081999,p922388707,p7639873463,p64097249707,p543588717599,p4651795964467,p40110222584903,p348051538488187,p3036297933591599,p26606632290481027,p234031491329027543,p2065109637074209867,trivial⟩,?_⟩
  intro prime
  have div : 617 ∣ 18271932534224519999 := ⟨29614153215923047,by decide +kernel⟩
  have e := (Nat.dvd_prime_two_le prime (show 2≤617 by decide)).mp div
  exact (by decide : 617≠18271932534224519999) e

end DigitalPrimeRunEighteen
#print axioms DigitalPrimeRunEighteen.digitalRun18
