import ClusterCore
namespace Cluster10
set_option autoImplicit false
def shapes : List (List ℕ) := [[0,2,6,12,14,20,24,26,30,32,42,44,54,62,72,80,86,96,102,110,116,122,132,140,144,146,150,156,164,174,182,186,194,200,206,210,212,216,224,234,242,252,254,264,266,270,272,276,284,290,296,306,312,320,326,336,342,350,354,356,366,374,380,384,392,402,410,416,420,422,426,432,440,444,450],
[0,2,6,12,14,20,24,26,30,32,42,44,54,62,72,80,86,96,102,110,116,122,132,140,144,146,150,156,164,174,182,186,194,200,206,210,212,216,224,234,240,242,252,254,264,266,270,272,276,284,290,296,306,312,320,326,336,342,350,354,356,366,374,380,384,392,402,410,416,420,422,432,440,444,450],
[0,2,6,12,14,20,24,26,30,32,42,44,54,62,72,80,86,96,102,110,116,122,132,140,144,146,150,156,164,174,182,186,194,200,206,210,216,224,234,240,242,252,254,264,266,270,272,276,284,290,296,306,312,320,326,336,342,350,354,356,366,374,380,384,392,402,410,416,420,422,426,432,440,444,450],
[0,6,10,18,24,28,30,34,40,48,58,66,70,76,84,94,96,100,108,114,124,130,138,144,154,160,166,174,178,180,184,186,196,198,208,210,216,226,234,240,244,250,256,264,268,276,286,294,300,304,306,310,318,328,334,340,348,354,364,370,378,388,396,406,408,418,420,424,426,430,436,438,444,448,450],
[0,6,10,18,28,30,34,40,48,58,66,70,76,84,94,96,100,108,114,124,130,138,144,154,160,166,174,178,180,184,186,196,198,208,210,216,226,234,238,240,244,250,256,264,268,276,286,294,300,304,306,310,318,328,334,340,348,354,364,370,378,388,396,406,408,418,420,424,426,430,436,438,444,448,450],
[0,6,10,18,24,28,30,34,40,48,58,66,70,76,84,94,96,100,108,114,124,130,138,144,154,160,166,174,178,180,184,186,196,198,208,216,226,234,238,240,244,250,256,264,268,276,286,294,300,304,306,310,318,328,334,340,348,354,364,370,378,388,396,406,408,418,420,424,426,430,436,438,444,448,450]]

def classify (k : ℕ) (u : List ℕ) : List ℕ → Bool
  | [] => decide (u.length < k) || shapes.contains u
  | p :: ps => if u.length < k then true else
      (List.range p).all fun r => r == 0 || classify k (step u p r) ps

theorem classify_sound {f : ℕ → ℕ} {k : ℕ} {u : List ℕ} {ps : List ℕ}
    (hs : u.Pairwise (· ≤ ·)) (hk : 0 < k) (h0 : f 0 = 0) (hf : StrictMono f)
    (hg : ∀ i, i+1 < k → f (i+1) ≤ f i + 10)
    (hu : BoundedBy f k u)
    (ha : ∀ p ∈ ps, ∃ r < p, ∀ i < k, f i % p ≠ r)
    (hbad : ∀ s ∈ shapes, ¬BoundedBy f k s) : classify k u ps = false := by
  induction ps generalizing u with
  | nil =>
    have hn : u ∉ shapes := fun h => hbad u h hu
    simp [classify,hn,Nat.not_lt_of_ge (enough_slots hu hf)]
  | cons p ps ih =>
    obtain ⟨r, hr, hp⟩ := ha p (by simp)
    rw [classify, if_neg (by simpa using enough_slots hu hf)]
    rw [Bool.eq_false_iff]
    intro ht
    have h := List.all_eq_true.mp ht r (List.mem_range.mpr hr)
    have hr0 : r ≠ 0 := by simpa [h0, ne_comm] using hp 0 hk
    have haveFalse := ih (step_sorted hs p r) (step_covers hs h0 hg hu hp)
      (fun q hq => ha q (by simp [hq]))
    simp [haveFalse, hr0] at h

theorem classify_short {u : List ℕ} {k : ℕ} (h : u.length < k) (ps : List ℕ) :
    classify k u ps = true := by cases ps <;> simp [classify, h]

theorem class_node (k : ℕ) (u : List ℕ) (p : ℕ) (ps rs : List ℕ)
    (hd : (List.range p).all (fun r => r == 0 || rs.contains r || decide ((step u p r).length < k)) = true)
    (hl : ∀ r ∈ rs, classify k (step u p r) ps = true) : classify k u (p :: ps) = true := by
  rw [classify]
  split
  · rfl
  · apply List.all_eq_true.mpr
    intro r hr
    by_cases h0 : r = 0
    · simp [h0]
    by_cases hrs : r ∈ rs
    · simp [hl r hrs]
    have h := List.all_eq_true.mp hd r hr
    simp [h0, hrs] at h
    simp [classify_short h ps]

end Cluster10