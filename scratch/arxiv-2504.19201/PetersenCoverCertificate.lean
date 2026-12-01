import Mathlib

/-! Exact fixed-boundary five-cycle double-cover enumerators of Petersen minus vertex 0.
The incident edges at the deleted vertex carry L0,L4,L5. The four cotree
edges carry X9,X13,X12,X8. Every other label is determined by the even-degree
constraint via bitwise xor. A valid completion contributes 16384^d, where d is
the number of internal vertices missed by color 0. -/
namespace PetersenCoverCertificate




def fill (l0 l4 l5 x9 x13 x12 x8 : ℕ) : Fin 15 → ℕ :=
  let e3 := l4 ^^^ x9
  let e10 := l5 ^^^ x13
  let e14 := x9 ^^^ x12
  let e7 := e10 ^^^ x12
  let e11 := x8 ^^^ x13
  let e2 := e3 ^^^ x8
  let e6 := e11 ^^^ e14
  let e1 := e2 ^^^ e7
  ![l0,e1,e2,e3,l4,l5,e6,e7,x8,x9,e10,e11,x12,x13,e14]

/-- At each of the ten vertices one incident label is the xor of the other two. -/
def conserved (e : Fin 15 → ℕ) : Prop :=
  e 10 = e 5 ^^^ e 13 ∧ e 3 = e 4 ^^^ e 9 ∧ e 14 = e 9 ^^^ e 12 ∧
  e 11 = e 8 ^^^ e 13 ∧ e 7 = e 10 ^^^ e 12 ∧ e 2 = e 3 ^^^ e 8 ∧
  e 6 = e 11 ^^^ e 14 ∧ e 1 = e 2 ^^^ e 7 ∧ e 0 = e 1 ^^^ e 6 ∧
  e 0 = e 4 ^^^ e 5

theorem reconstruction (e : Fin 15 → ℕ) (h : conserved e) :
    e = fill (e 0) (e 4) (e 5) (e 9) (e 13) (e 12) (e 8) := by
  obtain ⟨h10,h3,h14,h11,h7,h2,h6,h1,_,_⟩ := h
  funext t
  fin_cases t <;> simp [fill,h1,h2,h3,h6,h7,h10,h11,h14]

theorem fill_conserved (l0 l4 l5 x9 x13 x12 x8 : ℕ) (h : l0 = l4 ^^^ l5) :
    conserved (fill l0 l4 l5 x9 x13 x12 x8) := by
  subst l0
  simp [conserved, fill]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  generalize l4.testBit i = a
  generalize l5.testBit i = b
  generalize x9.testBit i = c
  generalize x13.testBit i = d
  generalize x12.testBit i = e
  generalize x8.testBit i = f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide


def colors (f : ℕ → ℕ) : ℕ :=
  f 3 + f 5 + f 6 + f 9 + f 10 + f 12 + f 17 + f 18 + f 20 + f 24

def legal : ℕ → Bool
  | 3 | 5 | 6 | 9 | 10 | 12 | 17 | 18 | 20 | 24 => true
  | _ => false

def missedAt (x y : ℕ) : ℕ := if (x ||| y) % 2 = 0 then 1 else 0

def row (l0 l4 l5 x9 : ℕ) : ℕ :=
  let e3 := l4 ^^^ x9
  if !legal e3 then 0 else
    colors fun x13 =>
      let e10 := l5 ^^^ x13
      if !legal e10 then 0 else
        colors fun x12 =>
          let e14 := x9 ^^^ x12
          let e7 := e10 ^^^ x12
          if !(legal e14 && legal e7) then 0 else
            colors fun x8 =>
              let e11 := x8 ^^^ x13
              let e2 := e3 ^^^ x8
              let e6 := e11 ^^^ e14
              let e1 := e2 ^^^ e7
              if legal e11 && legal e2 && legal e6 && legal e1 then
                16384 ^ (missedAt l0 e1 + missedAt e1 e2 + missedAt e2 e3 +
                  missedAt e3 l4 + missedAt l5 e10 + missedAt e6 e11 +
                  missedAt e7 e10 + missedAt x8 e11 + missedAt x9 x12)
              else 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem visited_3 : row 3 5 6 3 = 4722654713245796925440 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem visited_5 : row 3 5 6 5 = 0 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem visited_6 : row 3 5 6 6 = 4722654713245796925440 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem visited_9 : row 3 5 6 9 = 9445165311304591785984 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem visited_10 : row 3 5 6 10 = 0 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem visited_12 : row 3 5 6 12 = 9445165311304591785984 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem visited_17 : row 3 5 6 17 = 9445165311304591785984 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem visited_18 : row 3 5 6 18 = 0 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem visited_20 : row 3 5 6 20 = 9445165311304591785984 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem visited_24 : row 3 5 6 24 = 0 := by decide

theorem visited_packed : colors (row 3 5 6) = 47225970671709960994816 := by
  simp only [colors, visited_3, visited_5, visited_6, visited_9, visited_10, visited_12, visited_17, visited_18, visited_20, visited_24]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem absent_3 : row 6 10 12 3 = 720611124751400961 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem absent_5 : row 6 10 12 5 = 0 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem absent_6 : row 6 10 12 6 = 432354360320589824 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem absent_9 : row 6 10 12 9 = 720611124751400961 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem absent_10 : row 6 10 12 10 = 0 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem absent_12 : row 6 10 12 12 = 432354360320589824 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem absent_17 : row 6 10 12 17 = 0 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem absent_18 : row 6 10 12 18 = 1008832704810074112 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem absent_20 : row 6 10 12 20 = 0 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem absent_24 : row 6 10 12 24 = 1008832704810074112 := by decide

theorem absent_packed : colors (row 6 10 12) = 4323596379764129794 := by
  simp only [colors, absent_3, absent_5, absent_6, absent_9, absent_10, absent_12, absent_17, absent_18, absent_20, absent_24]

/-- Each profile contains at most 10⁴ tested assignments, so base 16384 exceeds every coefficient. -/
theorem visited : (List.range 10).map (fun d => colors (row 3 5 6) / 16384^d % 16384) =
    [0,12,16,0,32,40,0,0,0,0] := by rw [visited_packed]; decide

theorem absent : (List.range 10).map (fun d => colors (row 6 10 12) / 16384^d % 16384) =
    [2,6,0,32,60,0,0,0,0,0] := by rw [absent_packed]; decide

end PetersenCoverCertificate
