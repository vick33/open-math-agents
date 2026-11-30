import OMAReductions.R_oeis_a362528_R2

/-!
# Span search and scarcity for Lucas-plus-square representations

The parent proves a uniform eighth-power bound on any four-representation total
in terms of its square-root span. This file gives a computable Boolean test for
every individual span, proves the equivalence with the original conjecture,
and checks the minimum spans.

There is also a global counting estimate. For every integer h≥1, the number
R(X) of totals at most X having two or more representations satisfies
R(X)^h ≤ C_h(X+1), with an explicit constant. Each pair of Lucas indices
yields divisors of one Lucas difference. There are only logarithmically many
indices, and the divisor function grows more slowly than any power. An
explicit construction in the opposite direction yields R(2^(12M+8)) ≥ M².
The divisor-pair enumeration also occurs in the earlier computational
handoffs by mikkolaaks0 and thehalvo.
-/

namespace A362528Details
open OMA.S_oeis_a362528 OMA.R_oeis_a362528_R2


/-- The factor polynomial in an exponent can be uniformly absorbed in a power of two. -/
theorem exponent_bound (h e : ℕ) (hh : 1 ≤ h) :
    (e+1)^h ≤ h^h * 2^e := by
  let t := e/h
  have hr := Nat.mod_lt e (by omega : 0<h)
  have he := Nat.mod_add_div e h
  have hsmall : e+1 ≤ h*(t+1) := by dsimp [t];rw [Nat.mul_add_one];omega
  have ht : t+1 ≤ 2^t := by
    induction t with
    | zero => decide
    | succ k ih => rw [pow_succ];omega
  calc
    (e+1)^h ≤ (h*(t+1))^h := Nat.pow_le_pow_left hsmall h
    _ ≤ (h*(2^t))^h := Nat.pow_le_pow_left (Nat.mul_le_mul_left h ht) h
    _ = h^h * 2^(t*h) := by rw [mul_pow,pow_mul]
    _ ≤ h^h * 2^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (by dsimp [t];rw [Nat.mul_comm];omega))

/-- A natural-number form of the classical subpower divisor bound, with an explicit constant. -/
theorem divisor_power_bound (h n : ℕ) (hh : 1 ≤ h) :
    n.divisors.card^h ≤ (h^h)^(2^h)*n := by
  by_cases hn : n=0
  · subst n
    simp [Nat.ne_of_gt (by omega : 0<h)]
  let c := h^h
  have hc : 0 < c := pow_pos (by omega) _
  let f := fun p : ℕ => if p < 2^h then c else 1
  have small : ∀ p ∈ n.primeFactors, (n.factorization p+1)^h ≤ f p * p^(n.factorization p) := by
    intro p hp
    let e := n.factorization p
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hlt : p < 2^h
    · simp only [f,if_pos hlt]
      exact (exponent_bound h e hh).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp2 e))
    · simp only [f,if_neg hlt,one_mul]
      have he : e+1 ≤ 2^e := by
        induction e with
        | zero => decide
        | succ k ih => rw [pow_succ];omega
      calc
        (e+1)^h ≤ (2^e)^h := Nat.pow_le_pow_left he _
        _ = (2^h)^e := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
        _ ≤ p^e := Nat.pow_le_pow_left (by omega) _
  have bound : n.primeFactors.prod f ≤ c^(2^h) := by
    let U := n.primeFactors ∪ Finset.range (2^h)
    have h₁ : n.primeFactors.prod f ≤ U.prod f :=
      Finset.prod_le_prod_of_subset_of_one_le' Finset.subset_union_left (by
        intro p _ _;split <;> omega)
    have h₂ : U.prod f = (Finset.range (2^h)).prod f := by
      symm
      apply Finset.prod_subset Finset.subset_union_right
      intro p hp hnot
      simp [show ¬ p<2^h by simpa using hnot]
    have h₃ : (Finset.range (2^h)).prod f = c^(2^h) := by
      calc
        _ = ∏ _p ∈ Finset.range (2^h), c := Finset.prod_congr rfl (fun p hp => if_pos (Finset.mem_range.mp hp))
        _ = _ := by simp
    exact h₁.trans (h₂.trans h₃).le
  calc
    n.divisors.card^h = ∏ p ∈ n.primeFactors, (n.factorization p + 1)^h := by
      rw [Nat.card_divisors hn,Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, f p * p^(n.factorization p) := Finset.prod_le_prod' small
    _ = n.primeFactors.prod f * n := by rw [Finset.prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := Nat.mul_le_mul_right _ bound

/-- The factor d=x-y of the difference v-u determines the common total:
the complementary factor (v-u)/d is x+y. -/
def pairTotals (u v : ℕ) : Finset ℕ :=
  (v-u).divisors.image fun d => v+(((v-u)/d-d)/2)^2

theorem mem_pairTotals {u v x y : ℕ} (huv : u<v) (he : u+x^2=v+y^2) :
    v+y^2 ∈ pairTotals u v := by
  have hxy : y<x := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hfac : (x-y)*(x+y)=v-u := by
    zify [hxy.le,huv.le] at he ⊢
    nlinarith
  have hdpos : 0<x-y := by omega
  have hdiv : (v-u)/(x-y)=x+y := by rw [← hfac,Nat.mul_div_cancel_left _ hdpos]
  refine Finset.mem_image.mpr ⟨x-y,Nat.mem_divisors.mpr ⟨⟨x+y,hfac.symm⟩,by omega⟩,?_⟩
  rw [hdiv,show (x+y-(x-y))/2=y by omega]

theorem pairTotals_card_le (u v : ℕ) : (pairTotals u v).card ≤ (v-u).divisors.card :=
  Finset.card_image_le

/-- A finite collection that covers every repeated total below 2^k. -/
def collisionCover (k : ℕ) : Finset ℕ :=
  let I := Finset.range (2*k+4)
  I.biUnion fun i => I.biUnion fun j =>
    if lucas j ≤ 2^k then pairTotals (lucas i) (lucas j) else ∅

theorem collision_mem {t k i j x y : ℕ} (ht : t≤2^k) (hne : i≠j)
    (hi : lucas i+x^2=t) (hj : lucas j+y^2=t) : t ∈ collisionCover k := by
  have hpair (i j x y : ℕ) (hij : lucas i<lucas j)
      (hi : lucas i+x^2=t) (hj : lucas j+y^2=t) : t∈collisionCover k := by
    have hi' : lucas i≤2^k := by omega
    have hj' : lucas j≤2^k := by omega
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (lucas_index hi'),Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_range.mpr (lucas_index hj'),?_⟩⟩
    rw [if_pos hj',← hj]
    exact mem_pairTotals hij (hi.trans hj.symm)
  rcases lt_or_gt_of_ne (fun h => hne (lucas_inj h)) with h | h
  · exact hpair i j x y h hi hj
  · exact hpair j i y x h hj hi

def maxDivisors (X : ℕ) : ℕ := (Finset.range (X+1)).sup fun d => d.divisors.card

theorem maxDivisors_power (h X : ℕ) (hh : 1≤h) :
    (maxDivisors X)^h ≤ (h^h)^(2^h)*X := by
  let I := Finset.range (X+1)
  have he : I.Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨d,hd,hmax⟩ := Finset.exists_mem_eq_sup I he (fun d => d.divisors.card)
  change I.sup _ ^ h ≤ _
  rw [hmax]
  exact (divisor_power_bound h d hh).trans (Nat.mul_le_mul_left _ (by have := Finset.mem_range.mp hd;omega))

theorem collisionCover_card (k : ℕ) :
    (collisionCover k).card ≤ (2*k+4)^2 * maxDivisors (2^k) := by
  let I := Finset.range (2*k+4)
  let A := maxDivisors (2^k)
  let T := fun i j => if lucas j ≤ 2^k then pairTotals (lucas i) (lucas j) else ∅
  have hcell : ∀ i j, (T i j).card ≤ A := by
    intro i j
    by_cases hj : lucas j≤2^k
    · simp only [T,if_pos hj]
      exact (pairTotals_card_le _ _).trans (Finset.le_sup (f:=fun d : ℕ => d.divisors.card)
        (Finset.mem_range.mpr (by omega)))
    · simp [T,hj]
  have hrow (i : ℕ) : (I.biUnion (T i)).card ≤ (2*k+4)*A := by
    calc
      _ ≤ ∑ j ∈ I, (T i j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ I, A := Finset.sum_le_sum fun j _ => hcell i j
      _ = _ := by simp [I]
  change (I.biUnion fun i => I.biUnion (T i)).card ≤ _
  calc
    _ ≤ ∑ i ∈ I, (I.biUnion (T i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, (2*k+4)*A := Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by simp [I,A,pow_two,Nat.mul_assoc]

/-- Count every total with at least two Lucas-plus-square representations, not only those
with four. -/
def fibre (t : ℕ) : Set (ℕ × ℕ) := {w | lucas w.1+w.2^2=t}

noncomputable def repeatedUpTo (X : ℕ) : Finset ℕ :=
  (Finset.range (X+1)).filter fun t => 2 ≤ (fibre t).ncard

theorem repeated_subset {X k : ℕ} (hX : X≤2^k) : repeatedUpTo X ⊆ collisionCover k := by
  intro t ht
  obtain ⟨htX,hcard⟩ := Finset.mem_filter.mp ht
  obtain ⟨⟨i,x⟩,⟨j,y⟩,hi,hj,hne⟩ := (Set.one_lt_ncard_iff (finite_fibre t)).mp hcard
  change lucas i+x^2=t at hi
  change lucas j+y^2=t at hj
  have hij : i≠j := by
    rintro rfl
    have hy : x=y := by nlinarith
    exact hne (by simp [hy])
  exact collision_mem ((by have := Finset.mem_range.mp htX;omega : t≤X).trans hX) hij hi hj

def sparsityConstant (h : ℕ) : ℕ := 4^(4*h)*(4*h)^(4*h)*((2*h)^(2*h))^(2^(2*h))

theorem dyadic_subpower (h k : ℕ) (hh : 1≤h) :
    (collisionCover k).card^h ≤ sparsityConstant h * 2^k := by
  let C := ((2*h)^(2*h))^(2^(2*h))
  let M := maxDivisors (2^k)
  have hc : M^(2*h) ≤ C*2^k := maxDivisors_power (2*h) (2^k) (by omega)
  have hpoly : (2*k+4)^(4*h) ≤ (4^(4*h)*(4*h)^(4*h))*2^k := by
    calc
      _ ≤ (4*(k+1))^(4*h) := Nat.pow_le_pow_left (by omega) _
      _ = 4^(4*h)*(k+1)^(4*h) := mul_pow _ _ _
      _ ≤ 4^(4*h)*((4*h)^(4*h)*2^k) := Nat.mul_le_mul_left _ (exponent_bound _ _ (by omega))
      _ = _ := by ring
  have hlim : ((collisionCover k).card^h)^2 ≤ sparsityConstant h*(2^k)^2 := by
    calc
      _ = (collisionCover k).card^(2*h) := by rw [← pow_mul,Nat.mul_comm h 2]
      _ ≤ ((2*k+4)^2*M)^(2*h) := Nat.pow_le_pow_left (collisionCover_card k) _
      _ = (2*k+4)^(4*h)*M^(2*h) := by rw [mul_pow,← pow_mul];congr 2;omega
      _ ≤ ((4^(4*h)*(4*h)^(4*h))*2^k)*(C*2^k) := Nat.mul_le_mul hpoly hc
      _ = sparsityConstant h*(2^k)^2 := by dsimp [sparsityConstant,C];ring
  have hsq : sparsityConstant h*(2^k)^2 ≤ (sparsityConstant h*2^k)^2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2≠0) _)
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (hlim.trans hsq)

/-- For each h the count of all repeated totals through X, raised to h, is at most
a constant times X+1. In particular every positive power of X eventually dominates
the count after lowering its exponent slightly. -/
theorem subpower_count (h : ℕ) (hh : 1≤h) (X : ℕ) :
    (repeatedUpTo X).card^h ≤ (2*sparsityConstant h)*(X+1) := by
  let k := Nat.log 2 (X+1)+1
  have hx : X≤2^k := by
    have := Nat.lt_pow_succ_log_self (by decide : 1<2) (X+1)
    exact (by omega : X≤X+1).trans this.le
  have hhi : 2^k≤2*(X+1) := by
    dsimp [k];rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  calc
    _ ≤ (collisionCover k).card^h := Nat.pow_le_pow_left (Finset.card_le_card (repeated_subset hx)) _
    _ ≤ sparsityConstant h * 2^k := dyadic_subpower _ _ hh
    _ ≤ _ := by simpa [Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_left (sparsityConstant h) hhi

/-- Lucas parity repeats with period three. -/
theorem lucas_parity (r : ℕ) : lucas (3*r)%2=0 ∧ lucas (3*r+1)%2=1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.mul_succ]
    have h2 : lucas (3*r+2)=lucas (3*r+1)+lucas (3*r) := rfl
    have h3 : lucas (3*r+3)=lucas (3*r+2)+lucas (3*r+1) := rfl
    have h4 : lucas (3*r+3+1)=lucas (3*r+3)+lucas (3*r+2) := rfl
    omega

theorem lucas_upper (k : ℕ) : lucas k≤2^(k+1) := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k h h' =>
    change lucas (k+1)+lucas k ≤ 2^(k+2+1)
    rw [pow_succ 2 (k+2)]
    have he : 2^(k+1)≤2^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [Nat.mul_two] using Nat.add_le_add (show lucas (k+1)≤2^(k+2) from h') (h.trans he)

/-- An odd positive Lucas difference gives roots y and y+1. -/
def adjacentTotal (i j : ℕ) : ℕ := lucas j+((lucas j-lucas i)/2)^2

theorem adjacent_repeated {i j : ℕ} (hij : lucas i<lucas j)
    (hp : (lucas j-lucas i)%2=1) : 2≤(fibre (adjacentTotal i j)).ncard := by
  let y := (lucas j-lucas i)/2
  have he : lucas j=lucas i+2*y+1 := by dsimp [y];omega
  apply (Set.one_lt_ncard_iff (finite_fibre _)).mpr
  refine ⟨(i,y+1),(j,y),?_,rfl,?_⟩
  · change lucas i+(y+1)^2=lucas j+y^2
    nlinarith
  · intro h
    exact hij.ne (congrArg lucas (congrArg Prod.fst h))

theorem adjacent_lt_at_fixed {i i' j : ℕ} (hii : lucas i<lucas i') (hij : lucas i'<lucas j)
    (hi : (lucas j-lucas i)%2=1) (hi' : (lucas j-lucas i')%2=1) :
    adjacentTotal i' j < adjacentTotal i j := by
  have h : (lucas j-lucas i')/2 < (lucas j-lucas i)/2 := by omega
  exact Nat.add_lt_add_left (Nat.pow_lt_pow_left h (by decide : 2≠0)) _

theorem adjacent_at_most (i j : ℕ) : adjacentTotal i j ≤ (lucas j)^2 := by
  let v := lucas j
  let y := (lucas j-lucas i)/2
  have hv : 0<v := lucas_pos j
  have hy : y+1≤v := by dsimp [v,y];have := lucas_pos j;omega
  have h : (y+1)^2≤v^2 := Nat.pow_le_pow_left hy _
  have h' : y^2≤(v-1)^2 := Nat.pow_le_pow_left (by omega) _
  change v+y^2 ≤ v^2
  zify [show 1≤v by omega] at h' ⊢
  nlinarith

theorem adjacent_above {i j k : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hik : i≤k+1) (hjk : j≤k+1) : (lucas j)^2 < adjacentTotal i (k+4) := by
  have hi' := lucas_le_of_pos hi hik
  have hj' := lucas_le_of_pos hj hjk
  have hmon := lucas_le_of_pos (show 1≤k+1 by omega) (show k+1≤k+2 by omega)
  have he : lucas (k+4)=lucas (k+1)+2*lucas (k+2) := by
    change (lucas (k+2)+lucas (k+1))+lucas (k+2)=_
    omega
  have hy : lucas j ≤ (lucas (k+4)-lucas i)/2 := by omega
  have hs := Nat.pow_le_pow_left hy 2
  have := lucas_pos (k+4)
  unfold adjacentTotal
  omega

/-- Independent choices of two indices produce M² distinct repeated totals. -/
def gridTotal (M : ℕ) (u : Fin M × Fin M) : ℕ :=
  adjacentTotal (3*u.1.val+1) (3*(M+u.2.val+2))

theorem grid_separated {M : ℕ} {u v : Fin M × Fin M} (h : u.2.val<v.2.val) :
    gridTotal M u < gridTotal M v := by
  let j := 3*(M+v.2.val+2)
  have hu := u.2.isLt
  have hv := v.1.isLt
  have hj : 4≤j := by dsimp [j];omega
  have hs := adjacent_above (i:=3*v.1.val+1) (j:=3*(M+u.2.val+2)) (k:=j-4)
    (by omega) (by omega) (by dsimp [j];omega) (by dsimp [j];omega)
  rw [show j-4+4=j by omega] at hs
  exact (adjacent_at_most _ _).trans_lt hs

theorem grid_inj (M : ℕ) : Function.Injective (gridTotal M) := by
  rintro ⟨i,b⟩ ⟨i',b'⟩ he
  have hb : b=b' := by
    rcases lt_trichotomy b.val b'.val with h | h | h
    · exact (ne_of_lt (grid_separated (u:=(i,b)) (v:=(i',b')) h) he).elim
    · exact Fin.ext h
    · exact (ne_of_gt (grid_separated (u:=(i',b')) (v:=(i,b)) h) he).elim
  subst b'
  have one (u v : Fin M) (h : u.val<v.val) :
      gridTotal M (v,b)<gridTotal M (u,b) := by
    let j := 3*(M+b.val+2)
    have h₁ := lucas_lt_of_pos (i:=3*u.val+1) (j:=3*v.val+1) (by omega) (by omega)
    have h₂ := lucas_lt_of_pos (i:=3*v.val+1) (j:=j) (by omega) (by dsimp [j];have := v.isLt;omega)
    have h₃ := (lucas_parity u.val).2
    have h₄ := (lucas_parity v.val).2
    have h₅ := (lucas_parity (M+b.val+2)).1
    change lucas j%2=0 at h₅
    change adjacentTotal (3*v.val+1) j < adjacentTotal (3*u.val+1) j
    exact adjacent_lt_at_fixed h₁ h₂ (by omega) (by omega)
  rcases lt_trichotomy i.val i'.val with h | h | h
  · exact ((one i i' h).not_ge he.le).elim
  · exact congrArg (fun x => (x,b)) (Fin.ext h)
  · exact ((one i' i h).not_ge he.ge).elim

theorem grid_mem (M : ℕ) (u : Fin M × Fin M) : gridTotal M u ∈ repeatedUpTo (2^(12*M+8)) := by
  let i := 3*u.1.val+1
  let j := 3*(M+u.2.val+2)
  have hji := lucas_lt_of_pos (i:=i) (j:=j) (by dsimp [i];omega) (by dsimp [i,j];have := u.1.isLt;omega)
  have he := (lucas_parity (M+u.2.val+2)).1
  have ho := (lucas_parity u.1.val).2
  change lucas j%2=0 at he
  change lucas i%2=1 at ho
  have cap : gridTotal M u ≤ 2^(12*M+8) := by
    calc
      _ ≤ (lucas j)^2 := adjacent_at_most _ _
      _ ≤ (2^(j+1))^2 := Nat.pow_le_pow_left (lucas_upper j) 2
      _ ≤ _ := by rw [← pow_mul];apply Nat.pow_le_pow_right (by decide);dsimp [j];have := u.2.isLt;omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),adjacent_repeated (i:=i) (j:=j) hji (by omega)⟩

theorem log_squared_lower (M : ℕ) : M^2 ≤ (repeatedUpTo (2^(12*M+8))).card := by
  let F : Fin M × Fin M → ↥(repeatedUpTo (2^(12*M+8))) := fun u => ⟨gridTotal M u,grid_mem M u⟩
  have h : Function.Injective F := fun _ _ he => grid_inj M (congrArg Subtype.val he)
  simpa [pow_two] using Fintype.card_le_of_injective F h

/-- Consecutive Lucas values, computed as a pair so finite tests can share that recurrence. -/
def lucasPair : ℕ → ℕ × ℕ
  | 0 => (2,1)
  | n+1 => let v := lucasPair n; (v.2,v.1+v.2)

theorem lucasPair_spec (i : ℕ) : lucasPair i=(lucas i,lucas (i+1)) := by
  induction i with
  | zero => rfl
  | succ i ih => simp [lucasPair,ih,lucas,Nat.add_comm]

/-- Every Lucas index relevant to a quartet of span D lies below this logarithmic bound. -/
def indexCap (D : ℕ) : ℕ := 2*(Nat.log 2 (4*D^8+1)+1)+4

theorem indexCap_ok {i D : ℕ} (h : lucas i≤4*D^8) : i < indexCap D := by
  apply lucas_index
  exact h.trans ((by omega : 4*D^8≤4*D^8+1).trans (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le)

/-- Lucas indices whose square root belongs to the closed interval [z,z+D]. -/
def windowIndices (D z t : ℕ) : Finset ℕ :=
  (Finset.range (indexCap D)).filter fun i =>
    let v := (lucasPair i).1
    let y := (t-v).sqrt
    v≤t ∧ y^2=t-v ∧ z≤y ∧ y≤z+D

theorem mem_windowIndices {D z t i y : ℕ} (ht : t≤4*D^8) (h : lucas i+y^2=t)
    (hl : z≤y) (hu : y≤z+D) : i∈windowIndices D z t := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (indexCap_ok (by omega)),?_⟩
  simp only [lucasPair_spec,show t-lucas i=y^2 by omega,Nat.sqrt_eq']
  exact ⟨by omega,True.intro,hl,hu⟩

theorem window_card_le (D z t : ℕ) : (windowIndices D z t).card ≤ (fibre t).ncard := by
  classical
  let f := fun i : ℕ => (i,(t-lucas i).sqrt)
  have hinj : Function.Injective f := fun _ _ he => congrArg Prod.fst he
  have hsub : (windowIndices D z t).image f ⊆ (finite_fibre t).toFinset := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    have hg := (Finset.mem_filter.mp hi).2
    simp only [lucasPair_spec] at hg
    apply (finite_fibre t).mem_toFinset.mpr
    change lucas i+(t-lucas i).sqrt^2=t
    omega
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj,← Set.ncard_eq_toFinset_card _ (finite_fibre t)] at hc

/-- Test one choice of extreme Lucas indices. The extreme squares determine z exactly. -/
def extremeTest (D l k : ℕ) : Bool :=
  let v := (lucasPair k).1
  let w := (lucasPair l).1
  let z := ((v-w)/D-D)/2
  let t := v+z^2
  decide (w<v ∧ t≤4*D^8 ∧ w+(z+D)^2=t) && decide (4≤(windowIndices D z t).card)

/-- A finite arithmetic test for a quartet of prescribed square-root span D. -/
def badSpan (D : ℕ) : Bool :=
  (List.range (indexCap D)).any fun l => (List.range (indexCap D)).any fun k => extremeTest D l k

theorem badSpan_sound {D : ℕ} (h : badSpan D=true) : ∃ t, 3<(fibre t).ncard := by
  obtain ⟨l,_,hl⟩ := List.any_eq_true.mp h
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hl
  simp only [extremeTest,Bool.and_eq_true,decide_eq_true_eq] at hk
  exact ⟨_,(by omega : 3<4).trans_le (hk.2.trans (window_card_le _ _ _))⟩

theorem four_detected {l i j k z a b c t : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hl : lucas l+(z+a+b+c)^2=t) (hi : lucas i+(z+a+b)^2=t)
    (hj : lucas j+(z+a)^2=t) (hk : lucas k+z^2=t) : badSpan (a+b+c)=true := by
  let D := a+b+c
  have hD : 0<D := by dsimp [D];omega
  have ht := four_span_bound_from (fun _ _ _ _ _ _ _ => triple_minimum_bound) ha hb hc hl hi hj hk
  have hsl : (z+a+b)^2<(z+a+b+c)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have hsi : (z+a)^2<(z+a+b)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have hsj : z^2<(z+a)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have hli : lucas l<lucas i := by omega
  have hij : lucas i<lucas j := by omega
  have hjk : lucas j<lucas k := by omega
  have hext : lucas k-lucas l = D*(2*z+D) := by
    dsimp [D]
    zify [hli.le.trans (hij.le.trans hjk.le)] at hl hk ⊢
    nlinarith
  have hz : ((lucas k-lucas l)/D-D)/2=z := by
    rw [hext,Nat.mul_div_cancel_left _ hD];omega
  have hl' : l∈windowIndices D z t := mem_windowIndices ht hl (by omega) (by dsimp [D];omega)
  have hi' : i∈windowIndices D z t := mem_windowIndices ht hi (by omega) (by dsimp [D];omega)
  have hj' : j∈windowIndices D z t := mem_windowIndices ht hj (by omega) (by dsimp [D];omega)
  have hk' : k∈windowIndices D z t := mem_windowIndices ht hk (by omega) (by dsimp [D];omega)
  have hne {p q : ℕ} (h : lucas p<lucas q) : p≠q := fun e => h.ne (congrArg lucas e)
  have hc₄ : ({l,i,j,k} : Finset ℕ).card=4 := by
    simp [hne hli,hne hij,hne hjk,hne (hli.trans hij),hne (hli.trans (hij.trans hjk)),hne (hij.trans hjk)]
  have hw : 4≤(windowIndices D z t).card := by
    rw [← hc₄];apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  apply List.any_eq_true.mpr
  refine ⟨l,List.mem_range.mpr (indexCap_ok (by omega)),List.any_eq_true.mpr
    ⟨k,List.mem_range.mpr (indexCap_ok (by omega)),?_⟩⟩
  change extremeTest D l k = true
  simp only [extremeTest,lucasPair_spec,hz,hk,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hli.trans (hij.trans hjk),ht,by simpa [D,Nat.add_assoc] using hl⟩,hw⟩
theorem no_four_iff : (∀ t, (fibre t).ncard≤3) ↔ ∀ D, badSpan D=false := by
  constructor
  · intro hn D
    by_contra! h
    obtain ⟨t,ht⟩ := badSpan_sound (by simpa using h)
    exact ht.not_ge (hn t)
  · intro hn t
    by_contra! h
    obtain ⟨l,i,j,k,z,a,b,c,ha,hb,hc,hl,hi,hj,hk⟩ := four_roots h
    exact Bool.false_ne_true ((hn _).symm.trans (four_detected ha hb hc hl hi hj hk))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem minimum_spans_verified : ∀ D : Fin 4, badSpan D = false := by decide +kernel

end A362528Details

theorem OMA.solution : OMA.R_oeis_a362528_R2.H1 := by
  intro i j k z a b t ha hb hij hik hi hj hk
  exact OMA.R_oeis_a362528_R2.triple_minimum_bound ha hb hij hik hi hj hk
