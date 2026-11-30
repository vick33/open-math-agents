import OMAStatements.S_oeis_a362528

/-!
# Four Lucas numbers and four squares at a fixed root span

Four representations of a total t with square-root diameter D imply t ≤ 4 D^8.
To see the arithmetic behind this bound, let three square roots be z, z+a and
z+a+b. Eliminating z gives an integral linear combination of three Lucas terms
equal to ab(a+b). Binet's formula separates it into conjugate powers. The
conjugate coefficient has absolute value at most 2(a+b); its product with the
original coefficient is a nonzero integer. This bounds the smallest of these
three Lucas terms by 2(a+b)^4. A fourth, larger square bounds the total by
the square of that Lucas term.

For each D, a finite test enumerates endpoint Lucas indices up to a logarithmic
bound. Their difference determines the smallest root. An integer square-root test
counts all representations between the endpoints. H1 is the three-term estimate
proved in this file. H2 asks whether the bounded test ever finds four roots.
The conjectured uniform upper bound of three remains open.
-/

namespace OMA.R_oeis_a362528_R2
open OMA.S_oeis_a362528

theorem lucas_pos (i : ℕ) : 0 < lucas i := by
  induction i using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more i h h' => change 0<lucas (i+1)+lucas i;omega

theorem light_lucas_grow (i : ℕ) : 2^(i/2) ≤ lucas (i+1) := by
  induction i using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more i h h' =>
    have hpos := lucas_pos i
    have hmono : lucas (i+1) ≤ lucas (i+2) := by change _ ≤ lucas (i+1)+lucas i;omega
    change 2^((i+2)/2) ≤ lucas (i+2)+lucas (i+1)
    rw [show (i+2)/2=i/2+1 by omega,pow_succ]
    omega

theorem lucas_index {i k : ℕ} (h : lucas i ≤ 2^k) : i<2*k+4 := by
  cases i with
  | zero => omega
  | succ i =>
    have hv := (light_lucas_grow i).trans h
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hv
    omega

theorem lucas_mono_tail : StrictMono (fun i => lucas (i+1)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := lucas_pos i
  change lucas (i+1)<lucas (i+1)+lucas i
  omega

theorem lucas_inj : Function.Injective lucas := by
  intro i j h
  have h2 (k : ℕ) : 2 < lucas (k+2) := by
    have hle := lucas_mono_tail.monotone (show 1≤k+1 by omega)
    change lucas 2 ≤ lucas (k+2) at hle
    exact (by decide : 2<lucas 2).trans_le hle
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => norm_num [lucas] at h
      | succ j => have := h2 j;change 2=lucas (j+2) at h;omega
  | succ i =>
    cases j with
    | zero =>
      cases i with
      | zero => norm_num [lucas] at h
      | succ i => have := h2 i;change lucas (i+2)=2 at h;omega
    | succ j => exact congrArg Nat.succ (lucas_mono_tail.injective h)

theorem finite_fibre (t : ℕ) : ({w : ℕ × ℕ | lucas w.1+w.2^2=t} : Set (ℕ × ℕ)).Finite := by
  let k := Nat.log 2 (t+1)+1
  have ht : t ≤ 2^k := by
    have := Nat.lt_pow_succ_log_self (by decide : 1<2) (t+1)
    exact (by omega : t≤t+1).trans this.le
  apply ((Set.finite_Iio (2*k+4)).prod (Set.finite_Iic t)).subset
  intro w hw
  change lucas w.1+w.2^2=t at hw
  refine ⟨lucas_index (by omega),?_⟩
  have := Nat.le_self_pow (by decide : 2≠0) w.2
  change w.2≤t
  omega

theorem lucas_le_of_pos {i j : ℕ} (hi : 1 ≤ i) (hij : i≤j) : lucas i≤lucas j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  exact lucas_mono_tail.monotone (by omega)

theorem lucas_lt_of_pos {i j : ℕ} (hi : 1 ≤ i) (hij : i<j) : lucas i<lucas j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  exact lucas_mono_tail (by omega)

/-- Simultaneous integral coordinates for powers of the two roots of X²-X-1. -/
theorem golden_coordinates (n : ℕ) :
    ∃ a b : ℤ, Real.goldenRatio^n = (a:ℝ)+b*Real.goldenRatio ∧
      Real.goldenConj^n = (a:ℝ)+b*Real.goldenConj := by
  induction n with
  | zero => exact ⟨1,0,by norm_num,by norm_num⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb⟩ := ih
    refine ⟨b,a+b,?_,?_⟩
    · rw [pow_succ,ha];push_cast
      linear_combination (b:ℝ)*Real.goldenRatio_sq
    · rw [pow_succ,hb];push_cast
      linear_combination (b:ℝ)*Real.goldenConj_sq

theorem lucas_binet (n : ℕ) :
    (lucas n:ℝ)=Real.goldenRatio^n+Real.goldenConj^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simp [lucas]
  | more n h h' =>
    change ((lucas (n+1)+lucas n : ℕ):ℝ)=_
    push_cast
    rw [h,h',pow_add Real.goldenRatio n 2,pow_add Real.goldenConj n 2,
      Real.goldenRatio_sq,Real.goldenConj_sq,pow_succ,pow_succ]
    ring

theorem abs_conjugate_pow (n : ℕ) : |Real.goldenConj^n| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_lt_goldenConj.le,Real.goldenConj_neg.le.trans (by norm_num)⟩)

theorem integer_linear_ne_zero {x : ℝ} (hx : Irrational x) {a b : ℤ}
    (hne : a≠0 ∨ b≠0) : (a:ℝ)+b*x≠0 := by
  intro h
  by_cases hb : b=0
  · subst b
    simp at h
    exact hne.elim (fun ha => ha h) (by simp)
  · apply hx.ne_rational (-a) b
    apply (eq_div_iff (by exact_mod_cast hb)).mpr
    push_cast
    linarith

theorem golden_norm_one {a b : ℤ} (hne : a≠0 ∨ b≠0) :
    1 ≤ |(a:ℝ)+b*Real.goldenRatio| * |(a:ℝ)+b*Real.goldenConj| := by
  let v : ℤ := a^2+a*b-b^2
  have he : ((a:ℝ)+b*Real.goldenRatio)*((a:ℝ)+b*Real.goldenConj)=(v:ℝ) := by
    calc
      _ = (a:ℝ)^2+a*b*(Real.goldenRatio+Real.goldenConj)+b^2*(Real.goldenRatio*Real.goldenConj) := by ring
      _ = _ := by dsimp [v];push_cast;rw [Real.goldenRatio_add_goldenConj,Real.goldenRatio_mul_goldenConj];ring
  have hv : v≠0 := by
    intro hz
    rw [hz,Int.cast_zero] at he
    exact (mul_ne_zero (integer_linear_ne_zero Real.goldenRatio_irrational hne)
      (integer_linear_ne_zero Real.goldenConj_irrational hne)) he
  rw [← abs_mul,he]
  have h : (1:ℤ) ≤ |v| := by have := abs_pos.mpr hv;omega
  exact_mod_cast h

/-- An integral relation between three shifted Lucas terms gives a uniform bound on the
first term, independent of both shifts. The conjugate coefficients form an integer norm. -/
theorem shifted_trace_bound {i r s a b T : ℕ} (ht : 0<T)
    (h : (a+b)*lucas (i+r)=a*lucas i+b*lucas (i+s)+T) :
    lucas i ≤ 2*(a+b)*(T+2*(a+b))+1 := by
  let A : ℝ := ((a+b:ℕ):ℝ)*Real.goldenRatio^r-a-b*Real.goldenRatio^s
  let B : ℝ := ((a+b:ℕ):ℝ)*Real.goldenConj^r-a-b*Real.goldenConj^s
  let U : ℝ := (a:ℝ)+b
  have hU : 0≤U := by dsimp [U];positivity
  obtain ⟨ar,br,hr₁,hr₂⟩ := golden_coordinates r
  obtain ⟨as',bs,hs₁,hs₂⟩ := golden_coordinates s
  let x : ℤ := ((a:ℤ)+b)*ar-a-b*as'
  let y : ℤ := ((a:ℤ)+b)*br-b*bs
  have hA : A=(x:ℝ)+y*Real.goldenRatio := by
    dsimp [A,x,y];rw [hr₁,hs₁];push_cast;ring
  have hB : B=(x:ℝ)+y*Real.goldenConj := by
    dsimp [B,x,y];rw [hr₂,hs₂];push_cast;ring
  have he : A*Real.goldenRatio^i+B*Real.goldenConj^i=(T:ℝ) := by
    have hc : ((a:ℝ)+b)*(lucas (i+r):ℝ)=a*(lucas i:ℝ)+b*(lucas (i+s):ℝ)+T := by exact_mod_cast h
    rw [lucas_binet,lucas_binet,lucas_binet,pow_add,pow_add,pow_add,pow_add] at hc
    dsimp [A,B];push_cast;linear_combination hc
  have hne : x≠0 ∨ y≠0 := by
    by_contra! hz
    rw [hA,hB,hz.1,hz.2] at he
    simp at he
    exact ht.ne' (by exact_mod_cast he.symm)
  have hn : 1 ≤ |A| * |B| := by rw [hA,hB];exact golden_norm_one hne
  have hr := abs_le.mp (abs_conjugate_pow r)
  have hs := abs_le.mp (abs_conjugate_pow s)
  have hBsmall : |B| ≤ 2*U := by
    unfold B U;push_cast;apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (show 0≤(a:ℝ)+b by positivity) (sub_nonneg.mpr hr.2),
      mul_nonneg (show 0≤(a:ℝ)+b by positivity) (by linarith [hr.1] : 0≤Real.goldenConj^r+1),
      mul_nonneg (show 0≤(b:ℝ) by positivity) (sub_nonneg.mpr hs.2),
      mul_nonneg (show 0≤(b:ℝ) by positivity) (by linarith [hs.1] : 0≤Real.goldenConj^s+1)]
  have hg : 0≤Real.goldenRatio^i := pow_nonneg Real.goldenRatio_pos.le _
  have hab : |A| * Real.goldenRatio^i ≤ (T:ℝ)+2*U := by
    rw [← abs_of_nonneg hg,← abs_mul,show A*Real.goldenRatio^i=(T:ℝ)-B*Real.goldenConj^i by linarith]
    calc
      _ ≤ |(T:ℝ)| + |B*Real.goldenConj^i| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        have hh := mul_le_mul_of_nonneg_left (abs_conjugate_pow i) (abs_nonneg B)
        nlinarith
  have hφ : Real.goldenRatio^i ≤ 2*U*((T:ℝ)+2*U) := by
    calc
      _ ≤ (|A| * |B|)*Real.goldenRatio^i := by simpa using mul_le_mul_of_nonneg_right hn hg
      _ = |B| * (|A| * Real.goldenRatio^i) := by ring
      _ ≤ _ := mul_le_mul hBsmall hab (mul_nonneg (abs_nonneg _) hg) (by positivity)
  have hfinal : (lucas i:ℝ) ≤ 2*U*((T:ℝ)+2*U)+1 := by
    rw [lucas_binet]
    linarith [(abs_le.mp (abs_conjugate_pow i)).2]
  dsimp [U] at hfinal
  exact_mod_cast hfinal

theorem index_order_above_one {i j : ℕ} (hb : 2≤lucas i) (h : lucas i<lucas j) : i<j := by
  by_contra! hji
  by_cases hj : j=0
  · subst j;change lucas i<2 at h;omega
  · exact h.not_ge (lucas_le_of_pos (by omega) hji)

theorem triple_minimum_bound {i j k z a b t : ℕ} (ha : 0<a) (hb : 0<b)
    (hij : i≤j) (hik : i≤k)
    (hi : lucas i+(z+a+b)^2=t) (hj : lucas j+(z+a)^2=t) (hk : lucas k+z^2=t) :
    lucas i ≤ 2*(a+b)^4 := by
  let T := a*b*(a+b)
  have he : (a+b)*lucas j=a*lucas i+b*lucas k+T := by
    dsimp [T]
    zify at hi hj hk ⊢
    linear_combination ((a:ℤ)+b)*hj-a*hi-b*hk
  have he' : (a+b)*lucas (i+(j-i))=a*lucas i+b*lucas (i+(k-i))+T := by
    simpa [Nat.add_sub_of_le hij,Nat.add_sub_of_le hik,show i+(j-i)=j by omega,
      show i+(k-i)=k by omega] using he
  have hlim := shifted_trace_bound (show 0<T by dsimp [T];positivity) he'
  let u := a+b
  have hab : 4*a*b≤u^2 := by dsimp [u];zify;nlinarith [sq_nonneg ((a:ℤ)-b)]
  have hu : 2≤u := by dsimp [u];omega
  have h₂ : 4≤u^2 := by nlinarith only [Nat.pow_le_pow_left hu 2]
  have h₄ : 4*u^2≤u^4 := by nlinarith only [Nat.mul_le_mul_right (u^2) h₂]
  have hT : 4*u*T≤u^4 := by
    dsimp [T]
    change 4*u*(a*b*u)≤u^4
    nlinarith only [Nat.mul_le_mul_right (u^2) hab]
  change lucas i≤2*u^4
  change lucas i≤2*u*(T+2*u)+1 at hlim
  nlinarith only [hlim,hT,h₄,h₂]

/-- Every quartet of representations is bounded explicitly by the eighth power of its
square-root span. No bound on the Lucas indices is assumed. -/
theorem four_span_bound_from
    (small : ∀ i j k z a b t : ℕ, 0<a → 0<b → i≤j → i≤k → lucas i+(z+a+b)^2=t →
      lucas j+(z+a)^2=t → lucas k+z^2=t → lucas i≤2*(a+b)^4) {l i j k z a b c t : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hl : lucas l+(z+a+b+c)^2=t) (hi : lucas i+(z+a+b)^2=t)
    (hj : lucas j+(z+a)^2=t) (hk : lucas k+z^2=t) :
    t≤4*(a+b+c)^8 := by
  have hsq₁ : (z+a+b)^2<(z+a+b+c)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have hsq₂ : (z+a)^2<(z+a+b)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have hsq₃ : z^2<(z+a)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have h₀ := lucas_pos l
  have h₂ : 2≤lucas i := by omega
  have hx := small i j k z a b t ha hb (index_order_above_one h₂ (by omega : lucas i<lucas j)).le
    (index_order_above_one h₂ (by omega : lucas i<lucas k)).le hi hj hk
  let u := z+a+b
  have hbig : (u+1)^2≤(u+c)^2 := Nat.pow_le_pow_left (by omega) _
  have hroot : u+1≤lucas i := by
    change lucas l+(u+c)^2=t at hl
    change lucas i+u^2=t at hi
    nlinarith only [hl,hi,hbig,h₀]
  have ht : t≤(lucas i)^2 := by
    have hu : u^2≤(lucas i-1)^2 := Nat.pow_le_pow_left (by omega) _
    change lucas i+u^2=t at hi
    zify [show 1≤lucas i by omega] at hu ⊢
    nlinarith
  calc
    t ≤ (lucas i)^2 := ht
    _ ≤ (2*(a+b)^4)^2 := Nat.pow_le_pow_left hx _
    _ = 4*((a+b)^8) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- Four arbitrary representations can be arranged by their strictly increasing square roots. -/
theorem four_roots {t : ℕ} (ht : 3<({w : ℕ × ℕ | lucas w.1+w.2^2=t} : Set (ℕ × ℕ)).ncard) :
    ∃ l i j k z a b c, 0<a ∧ 0<b ∧ 0<c ∧
      lucas l+(z+a+b+c)^2=t ∧ lucas i+(z+a+b)^2=t ∧
      lucas j+(z+a)^2=t ∧ lucas k+z^2=t := by
  classical
  let S := (finite_fibre t).toFinset
  let R := S.image Prod.snd
  have hinj : Set.InjOn Prod.snd (↑S : Set (ℕ×ℕ)) := by
    rintro ⟨i,x⟩ h1 ⟨j,y⟩ h2 he
    have hi := (finite_fibre t).mem_toFinset.mp h1
    have hj := (finite_fibre t).mem_toFinset.mp h2
    change lucas i+x^2=t at hi
    change lucas j+y^2=t at hj
    change x=y at he
    subst y
    have hij := lucas_inj (by omega : lucas i=lucas j)
    simp [hij]
  have hcard : 4≤R.card := by
    rw [show R.card=S.card from Finset.card_image_of_injOn hinj,← Set.ncard_eq_toFinset_card _ (finite_fibre t)]
    exact ht
  obtain ⟨Q,hsub,hq⟩ := Finset.exists_subset_card_eq hcard
  let e := Q.orderEmbOfFin hq
  have hem (x : Fin 4) : ∃ k, lucas k+(e x)^2=t := by
    obtain ⟨⟨k,y⟩,hy,hxy⟩ := Finset.mem_image.mp (hsub (Q.orderEmbOfFin_mem hq x))
    have hg := (finite_fibre t).mem_toFinset.mp hy
    change lucas k+y^2=t at hg
    change y=e x at hxy
    exact ⟨k,hxy ▸ hg⟩
  obtain ⟨k,hk⟩ := hem 0
  obtain ⟨j,hj⟩ := hem 1
  obtain ⟨i,hi⟩ := hem 2
  obtain ⟨l,hl⟩ := hem 3
  have h01 := e.strictMono (show (0:Fin 4)<1 by decide)
  have h12 := e.strictMono (show (1:Fin 4)<2 by decide)
  have h23 := e.strictMono (show (2:Fin 4)<3 by decide)
  refine ⟨l,i,j,k,e 0,e 1-e 0,e 2-e 1,e 3-e 2,by omega,by omega,by omega,?_,?_,?_,hk⟩
  · simpa only [show e 0+(e 1-e 0)+(e 2-e 1)+(e 3-e 2)=e 3 by omega] using hl
  · simpa only [show e 0+(e 1-e 0)+(e 2-e 1)=e 2 by omega] using hi
  · simpa only [show e 0+(e 1-e 0)=e 1 by omega] using hj


/-- The polar relation between three square roots bounds the first Lucas value. -/
def H1 : Prop := ∀ i j k z a b t : ℕ, 0<a → 0<b → i≤j → i≤k →
  lucas i+(z+a+b)^2=t → lucas j+(z+a)^2=t → lucas k+z^2=t → lucas i≤2*(a+b)^4

/-- For each root span and each choice of extreme Lucas indices, count the square roots
in the intervening window. Both endpoint index sets and the inner count are finite. -/
def H2 : Prop :=
  ∀ D : ℕ, 3≤D →
  let I := 2*(Nat.log 2 (4*D^8+1)+1)+4
  ∀ l k : Fin I,
    let v := lucas k
    let w := lucas l
    let z := ((v-w)/D-D)/2
    let t := v+z^2
    w<v → t≤4*D^8 → w+(z+D)^2=t →
    ((Finset.range I).filter fun i =>
      let y := (t-lucas i).sqrt
      lucas i≤t ∧ y^2=t-lucas i ∧ z≤y ∧ y≤z+D).card ≤ 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362528.main := by
  intro small test t
  by_contra! h
  obtain ⟨l,i,j,k,z,a,b,c,ha,hb,hc,hl,hi,hj,hk⟩ := four_roots h
  let D := a+b+c
  have hD : 3≤D := by dsimp [D];omega
  have ht := four_span_bound_from small ha hb hc hl hi hj hk
  let I := 2*(Nat.log 2 (4*D^8+1)+1)+4
  have index {u : ℕ} (hu : lucas u≤t) : u<I := by
    apply lucas_index
    exact (hu.trans ht).trans ((by omega : 4*D^8≤4*D^8+1).trans
      (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le)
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
    rw [hext,Nat.mul_div_cancel_left _ (by omega : 0<D)];omega
  let W := (Finset.range I).filter fun u =>
    let y := (t-lucas u).sqrt
    lucas u≤t ∧ y^2=t-lucas u ∧ z≤y ∧ y≤z+D
  have hmax := test D hD ⟨l,index (by omega)⟩ ⟨k,index (by omega)⟩
  dsimp only at hmax
  rw [hz,hk] at hmax
  have hle : W.card≤3 := hmax (hli.trans (hij.trans hjk)) ht (by simpa [D,Nat.add_assoc] using hl)
  have mem {u y : ℕ} (hy : lucas u+y^2=t) (hlo : z≤y) (hhi : y≤z+D) : u∈W := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (index (by omega)),?_⟩
    simp only [show t-lucas u=y^2 by omega,Nat.sqrt_eq']
    exact ⟨by omega,True.intro,hlo,hhi⟩
  have hl' : l∈W := mem hl (by omega) (by dsimp [D];omega)
  have hi' : i∈W := mem hi (by omega) (by dsimp [D];omega)
  have hj' : j∈W := mem hj (by omega) (by dsimp [D];omega)
  have hk' : k∈W := mem hk (by omega) (by dsimp [D];omega)
  have hne {p q : ℕ} (h : lucas p<lucas q) : p≠q := fun e => h.ne (congrArg lucas e)
  have hc₄ : ({l,i,j,k} : Finset ℕ).card=4 := by
    simp [hne hli,hne hij,hne hjk,hne (hli.trans hij),hne (hli.trans (hij.trans hjk)),hne (hij.trans hjk)]
  have hw : 4≤W.card := by
    rw [← hc₄];apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  omega

end OMA.R_oeis_a362528_R2
