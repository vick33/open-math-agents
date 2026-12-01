import Mathlib

/-!
Local solubility for the positive gap family attached to MSE 2751881.
The prime-field step uses Cauchy–Davenport for two cubes and a
nonzero square. The nonsingular square coordinate permits elementary
lifting at every prime except 2 and 3.
-/

namespace OMA.FourCubeGap

open Finset Polynomial
open scoped Pointwise BigOperators

noncomputable section

private theorem card_pow_fiber_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (s : Finset F) {d : ℕ} (hd : 0 < d) (y : F) :
    (s.filter (fun x => x^d = y)).card ≤ d := by
  let f : F[X] := X^d-C y
  have hn : f ≠ 0 := X_pow_sub_C_ne_zero hd _
  have hsub : s.filter (fun x => x^d=y) ⊆ f.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset,mem_roots hn]
    simpa [f,Polynomial.IsRoot,sub_eq_zero] using (Finset.mem_filter.mp hx).2
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le f.roots).trans
      (card_roots_X_pow_sub_C hd y))

private theorem card_nonzero_power_values {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 0 < d) :
    Fintype.card F-1 ≤ d * (((univ : Finset F).erase 0).image (fun x => x^d)).card := by
  let s := (univ : Finset F).erase 0
  let C := s.image (fun x => x^d)
  have hc : s.card = Fintype.card F-1 := by
    simp [s,Finset.card_erase_of_mem]
  calc
    _ = s.card := hc.symm
    _ = ∑ y ∈ C, (s.filter (fun x => x^d=y)).card :=
      Finset.card_eq_sum_card_image (fun x => x^d) s
    _ ≤ ∑ _y ∈ C, d := sum_le_sum (fun y _ => card_pow_fiber_le s hd y)
    _ = _ := by simp [C,s,Nat.mul_comm]

private theorem card_cube_values {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card F+2 ≤ 3 * ((univ : Finset F).image (fun x => x^3)).card := by
  let C := ((univ : Finset F).erase 0).image (fun x => x^3)
  have hzero : (0 : F) ∉ C := by
    intro h
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
    exact (pow_ne_zero _ (Finset.mem_erase.mp hx).1) he
  have hC : (univ : Finset F).image (fun x => x^3) = insert 0 C := by
    have hu : insert 0 ((univ : Finset F).erase 0) = univ := insert_erase (mem_univ _)
    rw [← hu,Finset.image_insert,zero_pow (by decide : (3:ℕ) ≠ 0)]
  have hbound := card_nonzero_power_values (F := F) (by decide : 0 < (3:ℕ))
  change Fintype.card F - 1 ≤ 3 * C.card at hbound
  rw [hC,card_insert_of_notMem hzero]
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  omega

private theorem two_ne_zero_zmod {p : ℕ} (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) hd
  omega

private theorem three_ne_zero_zmod {p : ℕ} (hp : 4 ≤ p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h
  have := Nat.le_of_dvd (by decide : 0 < (3:ℕ)) hd
  omega

private theorem coefficient_ne_zero {p : ℕ} [Fact p.Prime] (hp : 4 ≤ p) :
    (54 : ZMod p) ≠ 0 := by
  rw [show (54 : ZMod p) = 2*3^3 by norm_num]
  exact mul_ne_zero (two_ne_zero_zmod (by omega)) (pow_ne_zero _ (three_ne_zero_zmod hp))

/-- The nonzero square coordinate is available uniformly at every prime
p ≥ 7, so this prime-field solution is nonsingular. -/
theorem prime_field_cubes_square {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    {A : ZMod p} (hA : A ≠ 0) (n : ZMod p) :
    ∃ x y z : ZMod p, z ≠ 0 ∧ x^3+y^3+A*z^2 = n := by
  classical
  have hp' : Nat.Prime p := Fact.out
  let C := (univ : Finset (ZMod p)).image (fun x => x^3)
  let squares := ((univ : Finset (ZMod p)).erase 0).image (fun x => x^2)
  let D := squares.image (fun z => A*z)
  have hpC : p+2 ≤ 3*C.card := by
    simpa [C,ZMod.card] using (card_cube_values (F := ZMod p))
  have hdC : (C : Finset (ZMod p)).Nonempty :=
    ⟨0,Finset.mem_image.mpr ⟨0,mem_univ _,by simp⟩⟩
  have hdD : D.Nonempty := by
    refine ⟨A,Finset.mem_image.mpr ⟨1,?_,by simp⟩⟩
    exact Finset.mem_image.mpr ⟨1,by simp,by simp⟩
  have hds : D.card = squares.card :=
    Finset.card_image_of_injOn (fun x _ y _ h =>
      mul_left_cancel₀ hA h)
  have hpD : p-1 ≤ 2*D.card := by
    rw [hds]
    simpa [squares,ZMod.card] using
      (card_nonzero_power_values (F := ZMod p) (by decide : 0 < (2:ℕ)))
  have ht1 := ZMod.cauchy_davenport hp' hdC hdC
  have ht2 := ZMod.cauchy_davenport hp' (hdC.add hdC) hdD
  have hfull : p ≤ ((C+C)+D).card := by
    have hdpos : 1 ≤ D.card := Finset.card_pos.mpr hdD
    have hcpos : 1 ≤ C.card := Finset.card_pos.mpr hdC
    omega
  have hUniv : (C+C)+D = univ := by
    apply eq_univ_of_card
    rw [ZMod.card]
    exact le_antisymm (by simpa [ZMod.card] using card_le_univ ((C+C)+D)) hfull
  have hn : n ∈ (C+C)+D := by rw [hUniv]; exact mem_univ _
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hn
  obtain ⟨a₁,ha₁,a₂,ha₂,rfl⟩ := Finset.mem_add.mp ha
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha₁
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ha₂
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
  exact ⟨x,y,z,(Finset.mem_erase.mp hz).1,rfl⟩


private theorem integral_power_lift {p : ℕ} [Fact p.Prime] (f df : ℤ → ℤ)
    (hex : ∀ x h : ℤ, h^2 ∣ f (x+h) - f x - h*df x)
    (hdf : ∀ x y : ℤ, x ≡ y [ZMOD (p:ℤ)] →
      (df x : ZMod p) = (df y : ZMod p))
    {a n : ℤ} (ha : (f a : ZMod p) = (n : ZMod p)) (hu : (df a : ZMod p) ≠ 0) :
    ∀ k : ℕ, ∃ z : ℤ, f z ≡ n [ZMOD (p:ℤ)^(k+1)] ∧ z ≡ a [ZMOD (p:ℤ)] := by
  intro k
  induction k with
  | zero =>
    exact ⟨a,by simpa using (ZMod.intCast_eq_intCast_iff (f a) n p).mp ha,.rfl⟩
  | succ k ih =>
    obtain ⟨z,hz,hza⟩ := ih
    let m : ℤ := (p:ℤ)^(k+1)
    obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp hz
    change n-f z = m*r at hr
    have hu' : (df z : ZMod p) ≠ 0 := by rw [hdf z a hza]; exact hu
    let d : ℤ := (((r:ZMod p)/(df z:ZMod p)).val : ℕ)
    have hd : (d:ZMod p) = (r:ZMod p)/(df z:ZMod p) := by
      simp [d]
    have hdvd : (p:ℤ) ∣ r-d*df z := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp
      push_cast
      rw [hd,div_mul_cancel₀ _ hu']
    obtain ⟨j,hj⟩ := hdvd
    obtain ⟨c,hc⟩ := hex z (m*d)
    have hmp : (p:ℤ) ∣ m := by
      dsimp [m]
      rw [pow_succ]
      exact dvd_mul_left _ _
    obtain ⟨l,hl⟩ := hmp
    have hm2 : m^2 = m*p*l := by
      calc
        m^2 = m*m := by ring
        _ = m*((p:ℤ)*l) := congrArg (fun x : ℤ => m*x) hl
        _ = _ := by ring
    refine ⟨z+m*d,(Int.modEq_iff_dvd).mpr ?_,?_⟩
    · have hfac : (p:ℤ)^(k.succ+1) = m*p := by
        rw [show k.succ+1 = (k+1)+1 by omega, pow_succ]
      rw [hfac]
      refine ⟨j-l*d^2*c,?_⟩
      calc
        n-f (z+m*d) =
            (n-f z) - (f (z+m*d)-f z-(m*d)*df z) - (m*d)*df z := by ring
        _ = m*(r-d*df z)-(m*d)^2*c := by rw [hr,hc]; ring
        _ = m*p*(j-l*d^2*c) := by rw [hj,mul_pow,hm2]; ring
    · apply Int.ModEq.trans _ hza
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-l*d,?_⟩
      calc
        z-(z+m*d) = -(m*d) := by ring
        _ = _ := by rw [hl]; ring

/-- The gap polynomial with a free square variable. The registered family
uses z=k+1 with natural k, achievable after adding a modulus. -/
def gapPoly (a b z : ℤ) := (3*a+1)^3+(3*b+1)^3+54*z^2+2

private theorem cubes_square_at_five :
    ∀ A m : ZMod 5, ∃ x y z : ZMod 5, z ≠ 0 ∧ x^3+y^3+A*z^2=m := by decide

private theorem prime_at_least_five_cubes_square {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) {A : ZMod p} (hA : A ≠ 0) (n : ZMod p) :
    ∃ x y z : ZMod p, z ≠ 0 ∧ x^3+y^3+A*z^2=n := by
  have hp' : Nat.Prime p := Fact.out
  by_cases h7 : 7 ≤ p
  · exact prime_field_cubes_square h7 hA n
  · have h6 : p ≠ 6 := fun h => (by decide : ¬Nat.Prime 6) (h ▸ hp')
    have h5 : p=5 := by omega
    subst p
    exact cubes_square_at_five A n

private theorem gap_at_prime_ge_five {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (n : ℤ) (k : ℕ) :
    ∃ a b z : ℤ, gapPoly a b z ≡ n [ZMOD (p:ℤ)^(k+1)] := by
  obtain ⟨x,y,z,hz,h⟩ := prime_at_least_five_cubes_square hp (A := 54) (coefficient_ne_zero (by omega))
    ((n : ZMod p)-2)
  let a : ℤ := (((x-1)/3).val : ℕ)
  let b : ℤ := (((y-1)/3).val : ℕ)
  let c : ℤ := (z.val : ℕ)
  have hc : (c : ZMod p) = z := by simp [c]
  have h3 : (3:ZMod p) ≠ 0 := three_ne_zero_zmod (by omega)
  have ha_field : (3:ZMod p)*(a : ZMod p)+1 = x := by
    have ha' : (a : ZMod p) = (x-1)/3 := by simp [a]
    rw [ha',mul_comm,div_mul_cancel₀ _ h3,sub_add_cancel]
  have hb_field : (3:ZMod p)*(b : ZMod p)+1 = y := by
    have hb' : (b : ZMod p) = (y-1)/3 := by simp [b]
    rw [hb',mul_comm,div_mul_cancel₀ _ h3,sub_add_cancel]
  let f := gapPoly a b
  let df (t : ℤ) := 108*t
  have hex (t d : ℤ) : d^2 ∣ f (t+d)-f t-d*df t := by
    use 54
    dsimp [f,gapPoly,df]
    ring
  have hdf (t u : ℤ) (hmod : t ≡ u [ZMOD (p:ℤ)]) :
      (df t : ZMod p) = (df u : ZMod p) := by
    have hh := (ZMod.intCast_eq_intCast_iff t u p).mpr hmod
    dsimp [df]
    push_cast
    rw [hh]
  have hinit : (f c : ZMod p) = (n : ZMod p) := by
    dsimp [f,gapPoly]
    push_cast
    rw [ha_field,hb_field,hc]
    linear_combination h
  have hd0 : (df c : ZMod p) ≠ 0 := by
    dsimp [df]
    push_cast
    rw [hc,show (108 : ZMod p) = 2*54 by norm_num]
    exact mul_ne_zero (mul_ne_zero (two_ne_zero_zmod (by omega))
      (coefficient_ne_zero (by omega))) hz
  obtain ⟨u,hu,_⟩ := integral_power_lift f df hex hdf hinit hd0 k
  exact ⟨a,b,u,hu⟩


private theorem gap_at_two (n : ℤ) (k : ℕ) :
    ∃ a b z : ℤ, gapPoly a b z ≡ n [ZMOD (2:ℤ)^(k+1)] := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let b := n%2
  let f (a : ℤ) := gapPoly a b 1
  let df (a : ℤ) := 9*(3*a+1)^2
  have hex (a d : ℤ) : d^2 ∣ f (a+d)-f a-d*df a := by
    use 27*(3*a+1+d)
    dsimp [f,gapPoly,df]
    ring
  have hdf (a c : ℤ) (ha : a ≡ c [ZMOD (2:ℕ)]) :
      (df a : ZMod 2) = (df c : ZMod 2) := by
    have hh := (ZMod.intCast_eq_intCast_iff a c 2).mpr ha
    dsimp [df]
    push_cast
    rw [hh]
  have hinit : (f 0 : ZMod 2) = (n : ZMod 2) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mpr
    change (f 0)%2 = n%2
    have hb : n%2=0 ∨ n%2=1 := by omega
    rcases hb with hb | hb <;> norm_num [f,gapPoly,b,hb]
  have hd0 : (df 0 : ZMod 2) ≠ 0 := by decide
  obtain ⟨a,ha,_⟩ := integral_power_lift f df hex hdf hinit hd0 k
  exact ⟨a,b,1,ha⟩

private theorem gap_at_three (n : ℤ) (hn : n%9=4) (k : ℕ) :
    ∃ a b z : ℤ, gapPoly a b z ≡ n [ZMOD (3:ℤ)^(k+1)] := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h4 : 4 ≡ n [ZMOD 9] := by
    change (4:ℤ)%9 = n%9
    omega
  obtain ⟨m,hm⟩ := Int.modEq_iff_dvd.mp h4
  let f (a : ℤ) := 3*a^3+3*a^2+a+6
  let df (a : ℤ) := 9*a^2+6*a+1
  have hex (a d : ℤ) : d^2 ∣ f (a+d)-f a-d*df a := by
    use 9*a+3*d+3
    dsimp [f,df]
    ring
  have const_der (a : ℤ) : (df a : ZMod 3) = 1 := by
    dsimp [df]
    push_cast
    rw [show (9:ZMod 3)=0 by decide,show (6:ZMod 3)=0 by decide]
    ring
  have hdf (a c : ℤ) (_ : a ≡ c [ZMOD (3:ℕ)]) :
      (df a : ZMod 3) = (df c : ZMod 3) := by rw [const_der,const_der]
  have hinit : (f m : ZMod 3) = (m : ZMod 3) := by
    dsimp [f]
    push_cast
    rw [show (3:ZMod 3)=0 by decide,show (6:ZMod 3)=0 by decide]
    ring
  have hd0 : (df m : ZMod 3) ≠ 0 := by rw [const_der]; decide
  obtain ⟨a,ha,_⟩ := integral_power_lift f df hex hdf hinit hd0 k
  refine ⟨a,0,1,(Int.modEq_iff_dvd).mpr ?_⟩
  obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp ha
  refine ⟨9*q,?_⟩
  dsimp [gapPoly]
  dsimp [f] at hq
  linear_combination hm + 9*hq

/-- The gap polynomial has a solution modulo every prime power for
each integer target congruent to 4 modulo 9. -/
theorem gap_at_prime_power (n : ℤ) (hn : n%9=4) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ a b z : ℤ, gapPoly a b z ≡ n [ZMOD (p:ℤ)^k] := by
  cases k with
  | zero => exact ⟨0,0,0, by simp [Int.ModEq]⟩
  | succ k =>
    rcases (show p=2 ∨ p=3 ∨ 5≤p by
      have hp4 : p≠4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
      have := hp.two_le
      omega) with rfl | rfl | hp5
    · exact gap_at_two n k
    · exact gap_at_three n hn k
    · let : Fact p.Prime := ⟨hp⟩
      exact gap_at_prime_ge_five hp5 n k


/-- The excluded positive gap family appearing verbatim in R2.H1. -/
def gap (a b k : ℕ) := (3*a+1)^3+(3*b+1)^3+54*(k+1)^2+2

private theorem cast_gap (a b k : ℕ) :
    (gap a b k : ℤ) = gapPoly (a:ℤ) (b:ℤ) ((k:ℤ)+1) := by
  simp [gap,gapPoly]

private theorem gapPoly_modEq {m a b z A B Z : ℤ}
    (ha : a ≡ A [ZMOD m]) (hb : b ≡ B [ZMOD m]) (hz : z ≡ Z [ZMOD m]) :
    gapPoly a b z ≡ gapPoly A B Z [ZMOD m] :=
  ((((ha.mul_left 3).add_right 1).pow 3).add (((hb.mul_left 3).add_right 1).pow 3)
    |>.add ((hz.pow 2).mul_left 54)).add_right 2

private theorem gap_modEq {m a b k A B K : ℕ}
    (ha : a ≡ A [MOD m]) (hb : b ≡ B [MOD m]) (hk : k ≡ K [MOD m]) :
    gap a b k ≡ gap A B K [MOD m] := by
  apply Int.natCast_modEq_iff.mp
  rw [cast_gap,cast_gap]
  exact gapPoly_modEq (Int.natCast_modEq_iff.mpr ha) (Int.natCast_modEq_iff.mpr hb)
    ((Int.natCast_modEq_iff.mpr hk).add_right 1)

private theorem nat_residue {m : ℕ} (hm : 0 < m) (x : ℤ) :
    ∃ a : ℕ, (a : ℤ) ≡ x [ZMOD (m:ℤ)] := by
  refine ⟨(x%(m:ℤ)).toNat,?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  exact Int.mod_modEq _ _

private theorem gap_nat_of_gapPoly {m n : ℕ} (hm : 0 < m)
    {a b z : ℤ} (h : gapPoly a b z ≡ (n:ℤ) [ZMOD (m:ℤ)]) :
    ∃ A B K : ℕ, gap A B K ≡ n [MOD m] := by
  obtain ⟨A,hA⟩ := nat_residue hm a
  obtain ⟨B,hB⟩ := nat_residue hm b
  obtain ⟨K,hK⟩ := nat_residue hm (z-1)
  have hc : (K:ℤ)+1 ≡ z [ZMOD (m:ℤ)] := by simpa using hK.add_right 1
  refine ⟨A,B,K,Int.natCast_modEq_iff.mp ?_⟩
  rw [cast_gap]
  exact (gapPoly_modEq hA hB hc).trans h


private theorem moduli_from_prime_powers (g : ℕ → ℕ → ℕ → ℕ) {n : ℕ}
    (respect : ∀ {m a b k A B K : ℕ}, a ≡ A [MOD m] → b ≡ B [MOD m] →
      k ≡ K [MOD m] → g a b k ≡ g A B K [MOD m])
    (prime_powers : ∀ {p r : ℕ}, p.Prime → 0 < r →
      ∃ a b k : ℕ, g a b k ≡ n [MOD p^r]) {m : ℕ} (hm : 0 < m) :
    ∃ a b k : ℕ, g a b k ≡ n [MOD m] := by
  let P (m : ℕ) : Prop := 0 < m → ∃ a b k : ℕ, g a b k ≡ n [MOD m]
  have hP : ∀ m : ℕ, P m := by
    refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
    · intro p r hp hr _
      exact prime_powers hp hr
    · intro h
      omega
    · intro _
      exact ⟨0,0,0,Nat.modEq_one⟩
    · intro x y hx hy hcop hPx hPy _
      obtain ⟨a,b,k,h₁⟩ := hPx (by omega)
      obtain ⟨A,B,K,h₂⟩ := hPy (by omega)
      let a' := Nat.chineseRemainder hcop a A
      let b' := Nat.chineseRemainder hcop b B
      let k' := Nat.chineseRemainder hcop k K
      refine ⟨a'.val,b'.val,k'.val,(Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ?_⟩
      exact ⟨(respect a'.property.1 b'.property.1 k'.property.1).trans h₁,
        (respect a'.property.2 b'.property.2 k'.property.2).trans h₂⟩
  exact hP m hm

/-- All positive moduli admit natural witnesses for every fixed target
in the required class modulo nine. -/
theorem gap_every_modulus {n : ℕ} (hn : n%9=4) {m : ℕ} (hm : 0 < m) :
    ∃ a b k : ℕ, gap a b k ≡ n [MOD m] := by
  apply moduli_from_prime_powers gap gap_modEq _ hm
  intro p r hp _
  have hn' : (n:ℤ)%9=4 := by exact_mod_cast hn
  obtain ⟨a,b,z,h⟩ := gap_at_prime_power (n:ℤ) hn' hp r
  exact gap_nat_of_gapPoly (Nat.pow_pos hp.pos) (by exact_mod_cast h)

private theorem gap_mod_nine (a b k : ℕ) : gap a b k ≡ 4 [MOD 9] := by
  have h :
      gap a b k = 4+9*(3*a^3+3*a^2+a+3*b^3+3*b^2+b+6*(k+1)^2) := by
    unfold gap
    ring
  rw [h]
  exact Nat.add_modulus_mul_modEq_iff.mpr .rfl


private theorem image_modulus_of_local (g : ℕ → ℕ → ℕ → ℕ) {r : ℕ} (hr : r < 9)
    (respect : ∀ {m a b k A B K : ℕ}, a ≡ A [MOD m] → b ≡ B [MOD m] →
      k ≡ K [MOD m] → g a b k ≡ g A B K [MOD m])
    (hclass : ∀ a b k : ℕ, g a b k ≡ r [MOD 9])
    (growth : ∀ a b k : ℕ, k ≤ g a b k)
    (localSol : ∀ {n m : ℕ}, n%9=r → 0 < m → ∃ a b k, g a b k ≡ n [MOD m])
    {m : ℕ} (hm : 0 < m) (n B : ℕ) :
    (∃ a b k : ℕ, B < g a b k ∧ g a b k ≡ n [MOD m]) ↔
      n ≡ r [MOD m.gcd 9] := by
  constructor
  · rintro ⟨a,b,k,_,h⟩
    exact (h.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans
      ((hclass a b k).of_dvd (Nat.gcd_dvd_right _ _))
  · intro hn
    let N := Nat.chineseRemainder' hn
    have hN : N.val%9=r := by
      have hh := N.property.2
      change N.val%9 = r%9 at hh
      simpa [Nat.mod_eq_of_lt hr] using hh
    obtain ⟨a,b,k,h⟩ := localSol hN hm
    let K := k + (B+1)*m
    have hk : K ≡ k [MOD m] := Nat.add_mul_modulus_modEq_iff.mpr .rfl
    have hlarge : B+1 ≤ K := by
      have hh := Nat.mul_le_mul_left (B+1) (show 1 ≤ m by omega)
      dsimp [K]
      omega
    exact ⟨a,b,K, (Nat.lt_of_succ_le hlarge).trans_le (growth a b K),
      (respect .rfl .rfl hk).trans (h.trans N.property.1)⟩

/-- Exactly the classes compatible with residue four modulo nine occur
in the gap family, and each occurs at arbitrarily large arguments. -/
theorem gap_image_modulus {m : ℕ} (hm : 0 < m) (n B : ℕ) :
    (∃ a b k : ℕ, B < gap a b k ∧ gap a b k ≡ n [MOD m]) ↔
      n ≡ 4 [MOD m.gcd 9] := by
  apply image_modulus_of_local gap (by decide : (4:ℕ) < 9) gap_modEq gap_mod_nine ?_
    (fun hn hm' => gap_every_modulus hn hm') hm n B
  intro a b k
  have hp : k+1 ≤ (k+1)^2 := by
    simpa using Nat.pow_le_pow_right (show 1 ≤ k+1 by omega) (by decide : 1 ≤ 2)
  have hc := Nat.mul_le_mul_right ((k+1)^2) (show 1 ≤ 54 by decide)
  unfold gap
  omega


private def gapFivePoly (a b k : ℤ) := (3*a+2)^3+(3*b+2)^3+27*k*(k+1)+7

private theorem gapFive_square_exp (a b k d : ℤ) :
    d^2 ∣ gapFivePoly a b (k+d)-gapFivePoly a b k-d*(27*(2*k+1)) := by
  use 27
  unfold gapFivePoly
  ring

private theorem gapFive_square_derivative_congr {p : ℕ} (a b : ℤ)
    (h : a ≡ b [ZMOD (p:ℤ)]) :
    (((27*(2*a+1) : ℤ)) : ZMod p) = (((27*(2*b+1) : ℤ)) : ZMod p) := by
  have hh := (ZMod.intCast_eq_intCast_iff a b p).mpr h
  push_cast
  rw [hh]

private theorem int_affine_mod {p : ℕ} [Fact p.Prime] {A : ZMod p}
    (hA : A ≠ 0) (B x : ZMod p) : ∃ a : ℤ, A*(a : ZMod p)+B=x := by
  let a : ℤ := (((x-B)/A).val : ℕ)
  have he : (a : ZMod p) = (x-B)/A := by simp [a]
  refine ⟨a,?_⟩
  rw [he,mul_comm,div_mul_cancel₀ _ hA,sub_add_cancel]

private theorem gapFive_at_prime_ge_five {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (n : ℤ) (k : ℕ) :
    ∃ a b z : ℤ, gapFivePoly a b z ≡ n [ZMOD (p:ℤ)^(k+1)] := by
  have h2 : (2:ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
  have h3 : (3:ZMod p) ≠ 0 := three_ne_zero_zmod (by omega)
  have h4 : (4:ZMod p) ≠ 0 := by
    rw [show (4:ZMod p)=2*2 by norm_num]
    exact mul_ne_zero h2 h2
  have h27 : (27:ZMod p) ≠ 0 := by
    rw [show (27:ZMod p)=3^3 by norm_num]
    exact pow_ne_zero _ h3
  obtain ⟨x,y,z,hz,hxy⟩ := prime_at_least_five_cubes_square hp
    (div_ne_zero h27 h4) ((n:ZMod p)-1/4)
  obtain ⟨a,ha⟩ := int_affine_mod h3 2 x
  obtain ⟨b,hb⟩ := int_affine_mod h3 2 y
  obtain ⟨c,hc⟩ := int_affine_mod h2 1 z
  let f := gapFivePoly a b
  let df (t : ℤ) := 27*(2*t+1)
  have hquad :
      27*(c:ZMod p)*((c:ZMod p)+1)+7 = (27/4:ZMod p)*(2*(c:ZMod p)+1)^2+1/4 := by
    field_simp [h4]
    ring
  have hinit : (f c : ZMod p) = (n : ZMod p) := by
    dsimp [f,gapFivePoly]
    push_cast
    rw [ha,hb,add_assoc (x^3+y^3),hquad,hc]
    linear_combination hxy
  have hu : (df c : ZMod p) ≠ 0 := by
    dsimp [df]
    push_cast
    rw [hc]
    exact mul_ne_zero h27 hz
  obtain ⟨w,hw,_⟩ := integral_power_lift f df (gapFive_square_exp a b)
    gapFive_square_derivative_congr hinit hu k
  exact ⟨a,b,w,hw⟩

private theorem gapFive_at_two (n : ℤ) (k : ℕ) :
    ∃ a b z : ℤ, gapFivePoly a b z ≡ n [ZMOD (2:ℤ)^(k+1)] := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let b := (n+1)%2
  let f := gapFivePoly 0 b
  let df (t : ℤ) := 27*(2*t+1)
  have hinit : (f 0 : ZMod 2) = (n : ZMod 2) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mpr
    change (f 0)%2 = n%2
    rcases (show n%2=0 ∨ n%2=1 by omega) with hb | hb
    · have hbn : b=1 := by dsimp [b]; omega
      norm_num [f,gapFivePoly,hbn,hb]
    · have hbn : b=0 := by dsimp [b]; omega
      norm_num [f,gapFivePoly,hbn,hb]
  have hu : (df 0 : ZMod 2) ≠ 0 := by decide
  obtain ⟨w,hw,_⟩ := integral_power_lift f df (gapFive_square_exp 0 b)
    gapFive_square_derivative_congr hinit hu k
  exact ⟨0,b,w,hw⟩

private theorem gapFive_at_three (n : ℤ) (hn : n%9=5) (k : ℕ) :
    ∃ a b z : ℤ, gapFivePoly a b z ≡ n [ZMOD (3:ℤ)^(k+1)] := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h23 : 23 ≡ n [ZMOD 9] := by
    change (23:ℤ)%9 = n%9
    omega
  obtain ⟨m,hm⟩ := Int.modEq_iff_dvd.mp h23
  let f (a : ℤ) := 3*a^3+6*a^2+4*a
  let df (a : ℤ) := 9*a^2+12*a+4
  have hex (a d : ℤ) : d^2 ∣ f (a+d)-f a-d*df a := by
    use 9*a+3*d+6
    dsimp [f,df]
    ring
  have const_der (a : ℤ) : (df a : ZMod 3) = 1 := by
    dsimp [df]
    push_cast
    rw [show (9:ZMod 3)=0 by decide,show (12:ZMod 3)=0 by decide,
      show (4:ZMod 3)=1 by decide]
    ring
  have hdf (a c : ℤ) (_ : a ≡ c [ZMOD (3:ℕ)]) :
      (df a : ZMod 3) = (df c : ZMod 3) := by rw [const_der,const_der]
  have hinit : (f m : ZMod 3) = (m : ZMod 3) := by
    dsimp [f]
    push_cast
    rw [show (3:ZMod 3)=0 by decide,show (6:ZMod 3)=0 by decide,
      show (4:ZMod 3)=1 by decide]
    ring
  have hd0 : (df m : ZMod 3) ≠ 0 := by rw [const_der]; decide
  obtain ⟨a,ha,_⟩ := integral_power_lift f df hex hdf hinit hd0 k
  refine ⟨a,0,0,(Int.modEq_iff_dvd).mpr ?_⟩
  obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp ha
  refine ⟨9*q,?_⟩
  dsimp [gapFivePoly]
  dsimp [f] at hq
  linear_combination hm + 9*hq

private theorem gapFive_at_prime_power (n : ℤ) (hn : n%9=5) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    ∃ a b z : ℤ, gapFivePoly a b z ≡ n [ZMOD (p:ℤ)^k] := by
  cases k with
  | zero => exact ⟨0,0,0, by simp [Int.ModEq]⟩
  | succ k =>
    rcases (show p=2 ∨ p=3 ∨ 5≤p by
      have hp4 : p≠4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
      have := hp.two_le
      omega) with rfl | rfl | hp5
    · exact gapFive_at_two n k
    · exact gapFive_at_three n hn k
    · let : Fact p.Prime := ⟨hp⟩
      exact gapFive_at_prime_ge_five hp5 n k



/-- The excluded positive gap family appearing verbatim in R2.H2. -/
def gapFive (a b k : ℕ) := (3*a+2)^3+(3*b+2)^3+27*k*(k+1)+7

private theorem cast_gapFive (a b k : ℕ) :
    (gapFive a b k : ℤ) = gapFivePoly (a:ℤ) (b:ℤ) (k:ℤ) := by
  simp [gapFive,gapFivePoly]

private theorem gapFivePoly_modEq {m a b k A B K : ℤ}
    (ha : a ≡ A [ZMOD m]) (hb : b ≡ B [ZMOD m]) (hk : k ≡ K [ZMOD m]) :
    gapFivePoly a b k ≡ gapFivePoly A B K [ZMOD m] := by
  simpa [gapFivePoly,mul_assoc] using
    (((((ha.mul_left 3).add_right 2).pow 3).add (((hb.mul_left 3).add_right 2).pow 3)
      |>.add ((hk.mul (hk.add_right 1)).mul_left 27)).add_right 7)

private theorem gapFive_modEq {m a b k A B K : ℕ}
    (ha : a ≡ A [MOD m]) (hb : b ≡ B [MOD m]) (hk : k ≡ K [MOD m]) :
    gapFive a b k ≡ gapFive A B K [MOD m] := by
  apply Int.natCast_modEq_iff.mp
  rw [cast_gapFive,cast_gapFive]
  exact gapFivePoly_modEq (Int.natCast_modEq_iff.mpr ha) (Int.natCast_modEq_iff.mpr hb)
    (Int.natCast_modEq_iff.mpr hk)

/-- All positive moduli admit natural witnesses for each fixed target in
the class five modulo nine. -/
theorem gapFive_every_modulus {n : ℕ} (hn : n%9=5) {m : ℕ} (hm : 0 < m) :
    ∃ a b k : ℕ, gapFive a b k ≡ n [MOD m] := by
  apply moduli_from_prime_powers gapFive gapFive_modEq _ hm
  intro p r hp _
  have hn' : (n:ℤ)%9=5 := by exact_mod_cast hn
  obtain ⟨a,b,k,h⟩ := gapFive_at_prime_power (n:ℤ) hn' hp r
  have hpos : 0 < p^r := Nat.pow_pos hp.pos
  obtain ⟨A,hA⟩ := nat_residue hpos a
  obtain ⟨B,hB⟩ := nat_residue hpos b
  obtain ⟨K,hK⟩ := nat_residue hpos k
  refine ⟨A,B,K,Int.natCast_modEq_iff.mp ?_⟩
  rw [cast_gapFive]
  exact (gapFivePoly_modEq hA hB hK).trans (by exact_mod_cast h)

private theorem gapFive_mod_nine (a b k : ℕ) : gapFive a b k ≡ 5 [MOD 9] := by
  have h :
      gapFive a b k = 5+9*(2+3*a^3+6*a^2+4*a+3*b^3+6*b^2+4*b+3*k*(k+1)) := by
    unfold gapFive
    ring
  rw [h]
  exact Nat.add_modulus_mul_modEq_iff.mpr .rfl

/-- Exactly the classes compatible with residue five modulo nine occur
in the gap family, and each occurs at arbitrarily large arguments. -/
theorem gapFive_image_modulus {m : ℕ} (hm : 0 < m) (n B : ℕ) :
    (∃ a b k : ℕ, B < gapFive a b k ∧ gapFive a b k ≡ n [MOD m]) ↔
      n ≡ 5 [MOD m.gcd 9] := by
  apply image_modulus_of_local gapFive (by decide : (5:ℕ) < 9) gapFive_modEq gapFive_mod_nine ?_
    (fun hn hm' => gapFive_every_modulus hn hm') hm n B
  intro a b k
  have hk : k ≤ k*(k+1) := by
    simpa using Nat.mul_le_mul_left k (show 1 ≤ k+1 by omega)
  have hm' := Nat.mul_le_mul_right (k*(k+1)) (show 1 ≤ 27 by decide)
  have hc : 27*(k*(k+1)) = 27*k*(k+1) := by ring
  rw [hc] at hm'
  unfold gapFive
  omega


/-- The actual R2.H1 equation has no fixed-modulus obstruction, even with
all four side conditions imposed exactly. -/
theorem pair_congruence_four {n m : ℕ} (hn : n%9=4) (hm : 0 < m) :
    ∃ s t u v : ℤ, s%3=2 ∧ t%3=2 ∧ 2 ∣ s-3*u ∧ 2 ∣ t-3*v ∧
      (s^3+t^3+27*(s*u^2+t*v^2)) ≡ 4*(n:ℤ) [ZMOD (m:ℤ)] := by
  obtain ⟨a,b,k,h⟩ := gap_every_modulus hn hm
  let s : ℤ := 3*((a:ℤ)+b)+2
  let u : ℤ := (a:ℤ)-b
  let v : ℤ := 2*((k:ℤ)+1)
  have he : s^3+2^3+27*(s*u^2+2*v^2) = 4*(gap a b k:ℤ) := by
    rw [cast_gap]
    dsimp [s,u,v,gapPoly]
    ring
  refine ⟨s,2,u,v,?_,by decide,?_,?_,?_⟩
  · dsimp [s]
    omega
  · use 3*(b:ℤ)+1
    dsimp [s,u]
    ring
  · use 1-3*((k:ℤ)+1)
    dsimp [v]
    ring
  · rw [he]
    exact (Int.natCast_modEq_iff.mpr h).mul_left 4

/-- The actual R2.H2 equation, with negative target, likewise has no
fixed-modulus obstruction with the side conditions imposed exactly. -/
theorem pair_congruence_five {n m : ℕ} (hn : n%9=5) (hm : 0 < m) :
    ∃ s t u v : ℤ, s%3=2 ∧ t%3=2 ∧ 2 ∣ s-3*u ∧ 2 ∣ t-3*v ∧
      (s^3+t^3+27*(s*u^2+t*v^2)) ≡ 4*(-(n:ℤ)) [ZMOD (m:ℤ)] := by
  obtain ⟨a,b,k,h⟩ := gapFive_every_modulus hn hm
  let s : ℤ := -3*((a:ℤ)+b)-4
  let u : ℤ := (b:ℤ)-a
  let v : ℤ := -(2*(k:ℤ)+1)
  have he : s^3+(-1)^3+27*(s*u^2+(-1)*v^2) = -4*(gapFive a b k:ℤ) := by
    rw [cast_gapFive]
    dsimp [s,u,v,gapFivePoly]
    ring
  refine ⟨s,-1,u,v,?_,by decide,?_,?_,?_⟩
  · dsimp [s]
    omega
  · use -3*(b:ℤ)-2
    dsimp [s,u]
    ring
  · use 3*(k:ℤ)+1
    dsimp [v]
    ring
  · rw [he,← neg_mul_eq_mul_neg]
    exact (Int.natCast_modEq_iff.mpr h).mul_left (-4)

end

end OMA.FourCubeGap

#print axioms OMA.FourCubeGap.prime_field_cubes_square

#print axioms OMA.FourCubeGap.gap_image_modulus
#print axioms OMA.FourCubeGap.gapFive_image_modulus
#print axioms OMA.FourCubeGap.gap_every_modulus
#print axioms OMA.FourCubeGap.gapFive_every_modulus
#print axioms OMA.FourCubeGap.pair_congruence_four
#print axioms OMA.FourCubeGap.pair_congruence_five
