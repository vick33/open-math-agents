import ShuffleMidpoint
namespace OMA.ShuffleMidpoint

def Compatible (u v : List Bool) : Prop := ∃ x, Merge x x (u++v.reverse)

theorem compatible_swap (u v : List Bool) : Compatible u v ↔ Compatible v u := by
  change (∃ x, Merge x x _) ↔ ∃ x, Merge x x _
  rw [square_iff_midpoint,square_iff_midpoint]
  constructor <;> rintro ⟨q,hu,hv⟩ <;> exact ⟨q.reverse,hv,by simpa using hu⟩

theorem Merge.mapBits {x y w : List Bool} (h : Merge x y w) :
    Merge (x.map Bool.not) (y.map Bool.not) (w.map Bool.not) := by
  induction h with
  | nil => exact .nil
  | left a _ ih => exact .left (!a) ih
  | right a _ ih => exact .right (!a) ih

theorem compatible_not (u v : List Bool) : Compatible (u.map Bool.not) (v.map Bool.not) ↔ Compatible u v := by
  constructor <;> rintro ⟨x,h⟩
  · exact ⟨x.map Bool.not,by simpa [List.map_reverse,List.map_map,Function.comp_def] using h.mapBits⟩
  · exact ⟨x.map Bool.not,by simpa [List.map_reverse] using h.mapBits⟩

theorem Merge.countBits {x y w : List Bool} (h : Merge x y w) :
    x.count true + y.count true = w.count true := by
  induction h with
  | nil => simp
  | left a _ ih => cases a <;> simp at * <;> omega
  | right a _ ih => cases a <;> simp at * <;> omega

theorem compatible_parity {u v : List Bool} (h : Compatible u v) :
    u.count true % 2 = v.count true % 2 := by
  obtain ⟨x,hx⟩:=h
  have H:=hx.countBits
  simp only [List.count_append,List.count_reverse] at H
  omega

/-- At fixed parity the leading sign and the complemented interior identify the final bit. -/
def foldedKey (a : Bool) (mid : List Bool) : List Bool × Bool :=
  (if a then mid.map Bool.not else mid,a)

theorem foldedKey_injective_at_parity (a b z t : Bool) (u v : List Bool)
    (key : foldedKey a u = foldedKey b v)
    (parity : (a::(u++[z])).count true % 2 = (b::(v++[t])).count true % 2) :
    a::(u++[z]) = b::(v++[t]) := by
  have hab : a=b := congrArg Prod.snd key
  subst b
  have huv : u=v := by
    have H := congrArg Prod.fst key
    cases a with
    | false => simpa [foldedKey] using H
    | true =>
      have hh : u.map Bool.not = v.map Bool.not := by simpa [foldedKey] using H
      simpa [List.map_map,Function.comp_def] using congrArg (List.map Bool.not) hh
  subst v
  cases a <;> cases z <;> cases t <;> simp [List.count_append] at * <;> omega

theorem triangle_sum {ι : Type*} [Fintype ι] [LinearOrder ι] (f : ι→ι→ℕ)
    (sym : ∀ x y, f x y=f y x) :
    (∑ x, ∑ y, f x y) =
      ∑ x, ∑ y, if x<y then 2*f x y else if x=y then f x y else 0 := by
  classical
  let U x y := if x<y then f x y else 0
  let D x y := if x=y then f x y else 0
  have S : (∑ x, ∑ y,U y x)=∑ x, ∑ y,U x y := Finset.sum_comm
  have h (x y : ι) : f x y=U x y+U y x+D x y := by
    rcases lt_trichotomy x y with p|p|p
    · simp [U,D,p,not_lt_of_ge p.le,ne_of_lt p]
    · subst y;simp [U,D]
    · simp [U,D,p,not_lt_of_ge p.le,ne_of_gt p,sym x y]
  have k (x y : ι) : (if x<y then 2*f x y else if x=y then f x y else 0)=U x y+U x y+D x y := by
    by_cases q : x<y
    · simp [q,U,D,ne_of_lt q,two_mul]
    · simp [q,U,D]
  calc
    _ = ∑ x, ∑ y, (U x y + U y x + D x y) := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_congr rfl (fun y _=>h x y)
    _ = _ := by simp only [k,Finset.sum_add_distrib,S]

noncomputable def hit (x y : List Bool) : ℕ := by
  classical exact if Compatible x y then 1 else 0

def oriented (sign : Bool) (w : List Bool) := if sign then w.map Bool.not else w

noncomputable def normalizedHit (x y : List Bool) := hit x y+hit x (y.map Bool.not)

theorem hit_swap (x y : List Bool) : hit x y = hit y x := by
  classical simp only [hit,compatible_swap x y]
theorem hit_not (x y : List Bool) : hit (x.map Bool.not) (y.map Bool.not)=hit x y := by
  classical simp only [hit,compatible_not]

theorem normalizedHit_symm (x y : List Bool) : normalizedHit x y = normalizedHit y x := by
  have hx : hit x (y.map Bool.not)=hit y (x.map Bool.not) := by
    rw [hit_swap x,←hit_not y (x.map Bool.not)]
    simp [List.map_map,Function.comp_def]
  simp only [normalizedHit,hit_swap x y,hx]

/-- Every sign of each half is counted by doubling the upper triangle of representative pairs,
with diagonal entries counted once inside that triangle. -/
theorem signed_triangle {ι : Type*} [Fintype ι] [LinearOrder ι] (word : ι→List Bool) :
    (∑ x, ∑ y, ∑ a : Bool, ∑ b : Bool, hit (oriented a (word x)) (oriented b (word y))) =
      2 * ∑ x, ∑ y, if x<y then 2*normalizedHit (word x) (word y)
         else if x=y then normalizedHit (word x) (word y) else 0 := by
  have point (x y : ι) :
      (∑ a : Bool, ∑ b : Bool, hit (oriented a (word x)) (oriented b (word y))) =
        2*normalizedHit (word x) (word y) := by
    have h : hit ((word x).map Bool.not) (word y)=hit (word x) ((word y).map Bool.not) := by
      simpa [List.map_map,Function.comp_def] using hit_not (word x) ((word y).map Bool.not)
    simp only [Fintype.sum_bool,oriented,Bool.false_eq_true,if_false,if_true,hit_not,normalizedHit,h]
    omega
  simp_rw [point,←Finset.mul_sum]
  rw [triangle_sum (fun x y=>normalizedHit (word x) (word y)) (fun x y=>normalizedHit_symm _ _)]

end OMA.ShuffleMidpoint
#print axioms OMA.ShuffleMidpoint.foldedKey_injective_at_parity
#print axioms OMA.ShuffleMidpoint.signed_triangle

