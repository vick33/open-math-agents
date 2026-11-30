import Mathlib
import OMAStatements.S_oeis_a030063

/-!
Regular extension and descent for Diophantine triples over the positive integers.
See He, Togbé and Ziegler, There is no Diophantine quintuple, §3,
arXiv:1610.04020. The square and product identities are proved over ℤ.
-/

namespace DiophantineRegularDescent

/-- The extension value d₊ or d₋ according to whether ε is 1 or -1. -/
def extension (ε a b c r s t : ℤ) : ℤ :=
  a+b+c+2*a*b*c+2*ε*r*s*t

private theorem signed_regular_square {a b c r s t ε : ℤ}
    (hr : r^2=a*b+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1) (hε : ε^2=1) :
    (a*t+ε*r*s)^2 = a*(a+b+c+2*a*b*c+2*ε*r*s*t)+1 := by grind

/-- Both regular extension values satisfy the three pairwise square tests. -/
theorem extension_squares {a b c r s t ε : ℤ}
    (hr : r^2=a*b+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1) (hε : ε^2=1) :
    (a*t+ε*r*s)^2 = a*extension ε a b c r s t+1 ∧
    (b*s+ε*r*t)^2 = b*extension ε a b c r s t+1 ∧
    (c*r+ε*s*t)^2 = c*extension ε a b c r s t+1 := by
  refine ⟨signed_regular_square hr hs ht hε, ?_, ?_⟩
  · have hb := signed_regular_square (a:=b) (b:=a) (c:=c) (r:=r) (s:=t) (t:=s)
      (by simpa only [mul_comm b a] using hr) ht hs hε
    calc
      _ = _ := hb
      _ = _ := by unfold extension; ring
  · have hc := signed_regular_square (a:=c) (b:=a) (c:=b) (r:=s) (s:=t) (t:=r)
      (by simpa only [mul_comm c a] using hs)
      (by simpa only [mul_comm c b] using ht) hr hε
    calc
      _ = _ := hc
      _ = _ := by unfold extension; ring

/-- The product of the two regular extensions gives the elementary triple gap. -/
theorem extension_product {a b c r s t : ℤ}
    (hr : r^2=a*b+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1) :
    extension 1 a b c r s t * extension (-1) a b c r s t =
      (c-a-b)^2-4*r^2 := by
  unfold extension
  calc
    _ = (a+b+c+2*a*b*c)^2-4*r^2*s^2*t^2 := by ring
    _ = _ := by rw [hr,hs,ht]; ring

private theorem minus_nonnegative {a b c r s t : ℤ} (hb : 2 ≤ b)
    (hr : r^2=a*b+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1) :
    0 ≤ extension (-1) a b c r s t := by
  have H := (extension_squares hr hs ht (by norm_num : (-1:ℤ)^2=1)).2.1
  by_contra! h
  have hh : b*extension (-1) a b c r s t ≤ b*(-1) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  nlinarith only [H, hh, hb, sq_nonneg (b*s+(-1)*r*t)]

private theorem plus_gt {a b c r s t : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hr : r^2=a*b+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1) :
    4*a*b*c+c < extension 1 a b c r s t := by
  have hd : (r*s*t)^2-(a*b*c)^2 = 1+a*b+a*c+b*c+a*b*c*(a+b+c) := by
    rw [mul_pow,mul_pow,hr,hs,ht]
    ring
  have hn : 0 < 1+a*b+a*c+b*c+a*b*c*(a+b+c) := by positivity
  have hroot : a*b*c < r*s*t := by
    by_contra! h
    have hh := mul_le_mul h h (by positivity : 0 ≤ r*s*t) (by positivity : 0 ≤ a*b*c)
    nlinarith only [hd, hn, hh]
  unfold extension
  nlinarith only [ha,hb,hc,hroot]

/-- Every ordered positive Diophantine triple has c at least a+b+2√(ab+1). -/
theorem triple_gap {a b c r s t : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hr : r^2=a*b+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1) :
    a + b + 2*r ≤ c := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hd0 := minus_nonnegative (by omega : 2 ≤ b) hr hs ht
  have hp0 : 0 ≤ extension 1 a b c r s t := by
    have hh := plus_gt ha hb hc hr0 hs0 ht0 hr hs ht
    exact (by positivity : 0 ≤ 4*a*b*c+c).trans hh.le
  have hprod := extension_product hr hs ht
  have hD := mul_nonneg hp0 hd0
  have hle : a ≤ r := by
    by_contra! hh
    have hsquare := mul_le_mul hh.le hh.le hr0 ha.le
    have hmul := mul_lt_mul_of_pos_left hab ha
    nlinarith only [hsquare,hr,hmul]
  by_contra! hh
  have hp : 0 < (2*r-(c-a-b))*(2*r+(c-a-b)) :=
    mul_pos (by omega) (by omega)
  nlinarith only [hp,hprod,hD]

/-- The smaller regular extension is nonnegative and descends by a factor exceeding 4ab. -/
theorem minus_descent {a b c r s t : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hr : r^2=a*b+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1) :
    0 ≤ extension (-1) a b c r s t ∧ 4*a*b*extension (-1) a b c r s t < c := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hd0 := minus_nonnegative (by omega : 2 ≤ b) hr hs ht
  have hg := triple_gap ha hab hbc hr0 hs0 ht0 hr hs ht
  have hp : 4*a*b*c < extension 1 a b c r s t :=
    (show 4*a*b*c ≤ 4*a*b*c+c by omega).trans_lt (plus_gt ha hb hc hr0 hs0 ht0 hr hs ht)
  have hbound := mul_le_mul_of_nonneg_left hp.le hd0
  have hprod := extension_product hr hs ht
  have hpos : 0 < (c-(c-a-b))*(c+(c-a-b)) := mul_pos (by omega) (by omega)
  refine ⟨hd0, ?_⟩
  by_contra! h
  have hc' := mul_le_mul_of_nonneg_right h hc.le
  nlinarith only [hbound,hprod,hpos,sq_nonneg r,hc']

/-- Factoring the defining regular quadruple expression. -/
theorem regular_relation_factor {a b c d r s t : ℤ}
    (hr : r^2=a*b+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1) :
    (a+b-c-d)^2-4*(a*b+1)*(c*d+1) =
      (d-extension 1 a b c r s t)*(d-extension (-1) a b c r s t) := by
  calc
    _ = d^2-2*(a+b+c+2*a*b*c)*d+((c-a-b)^2-4*r^2) := by rw [hr]; ring
    _ = _ := by rw [← extension_product hr hs ht]; unfold extension; ring

/-- The only regular extension beyond c is d₊. -/
theorem regular_relation_iff_plus {a b c d r s t : ℤ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hr : r^2=a*b+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1) :
    (a+b-c-d)^2 = 4*(a*b+1)*(c*d+1) ↔ d=extension 1 a b c r s t := by
  have hb := ha.trans hab
  obtain ⟨he0, he⟩ := minus_descent ha hab hbc hr0 hs0 ht0 hr hs ht
  have hmul : extension (-1) a b c r s t ≤ 4*a*b*extension (-1) a b c r s t := by
    have h4 : 1 ≤ 4*a*b := by nlinarith only [ha,hb,mul_pos ha hb]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h4 he0
  have hnd : d-extension (-1) a b c r s t ≠ 0 := by omega
  rw [← sub_eq_zero, regular_relation_factor hr hs ht]
  exact ⟨fun h => sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hnd),
    fun h => by rw [h,sub_self,zero_mul]⟩


private theorem first_root_positive {a b c r s t : ℤ} (ha : 0 < a) (hle : a ≤ b+c)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hr : r^2=a*b+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1) :
    0 < r*s-a*t := by
  have hd : (r*s)^2-(a*t)^2 = a*(b+c-a)+1 := by
    rw [mul_pow,mul_pow,hr,hs,ht]
    ring
  have hpos : 0 < a*(b+c-a)+1 := by
    have h : 0 ≤ b+c-a := by omega
    positivity
  by_contra! h
  have hh : r*s ≤ a*t := by omega
  have hmul := mul_le_mul hh hh (by positivity : 0 ≤ r*s) (by positivity : 0 ≤ a*t)
  nlinarith only [hd,hpos,hmul]

/-- For c>b, the smaller extension of the triple is a predecessor of c.
The roots in the predecessor's extension are explicitly positive. -/
theorem descent_inverse {a b c r s t : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hr : r^2=a*b+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1) :
    let d := extension (-1) a b c r s t
    let u := r*s-a*t
    let v := r*t-b*s
    0 ≤ d ∧ 4*a*b*d < c ∧ 0 < u ∧ 0 < v ∧
      u^2=a*d+1 ∧ v^2=b*d+1 ∧ extension 1 a b d r u v = c := by
  dsimp only
  let d := extension (-1) a b c r s t
  let u := r*s-a*t
  let v := r*t-b*s
  change 0 ≤ d ∧ 4*a*b*d < c ∧ 0 < u ∧ 0 < v ∧
      u^2=a*d+1 ∧ v^2=b*d+1 ∧ extension 1 a b d r u v = c
  obtain ⟨hd0,hd⟩ := minus_descent ha hab hbc hr0 hs0 ht0 hr hs ht
  have hu : 0 < u := first_root_positive ha (by omega) hr0 hs0 ht0 hr hs ht
  have hv : 0 < v := first_root_positive (ha.trans hab) (by omega) hr0 ht0 hs0
    (by simpa only [mul_comm b a] using hr) ht hs
  obtain ⟨hu2,hv2,_⟩ := extension_squares hr hs ht (by norm_num : (-1:ℤ)^2=1)
  refine ⟨hd0,hd,hu,hv,?_,?_,?_⟩
  · calc
      u^2 = (a*t+(-1)*r*s)^2 := by dsimp [u]; ring
      _ = a*d+1 := hu2
  · calc
      v^2 = (b*s+(-1)*r*t)^2 := by dsimp [v]; ring
      _ = b*d+1 := hv2
  · calc
      extension 1 a b d r u v =
        a+b+(1+2*a*b)*d+2*r*((r^2+a*b)*s*t-r*b*s^2-r*a*t^2) := by
          unfold extension
          dsimp [u,v]
          ring
      _ = c := by
        rw [hr,hs,ht]
        dsimp [d]
        unfold extension
        ring_nf
        rw [hr]
        ring

/-- The gap is attained exactly when the descending extension is zero. -/
theorem gap_equality_iff_zero {a b c r s t : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hr : r^2=a*b+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1) :
    c = a+b+2*r ↔ extension (-1) a b c r s t = 0 := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hp := plus_gt ha hb hc hr0 hs0 ht0 hr hs ht
  have hp0 : 0 < extension 1 a b c r s t := by
    exact (by positivity : 0 < 4*a*b*c+c).trans hp
  have hprod := extension_product hr hs ht
  constructor
  · intro h
    have hzero : (c-a-b)^2-4*r^2=0 := by rw [h]; ring
    exact (mul_eq_zero.mp (hprod.trans hzero)).resolve_left hp0.ne'
  · intro h
    rw [h,mul_zero] at hprod
    have hg := triple_gap ha hab hbc hr0 hs0 ht0 hr hs ht
    by_contra! hn
    have hh : 0 < (c-a-b-2*r)*(c-a-b+2*r) := mul_pos (by omega) (by omega)
    nlinarith only [hprod,hh]



/-- The gap alternative in He, Togbé and Ziegler, Lemma 1. -/
theorem c_eq_euler_or_gt_four_ab {a b c r s t : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hr : r^2=a*b+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1) :
    c = a+b+2*r ∨ 4*a*b < c := by
  by_cases he : c=a+b+2*r
  · exact Or.inl he
  right
  have he0 : extension (-1) a b c r s t ≠ 0 :=
    fun h => he ((gap_equality_iff_zero ha hab hbc hr0 hs0 ht0 hr hs ht).mpr h)
  obtain ⟨hd0,hd⟩ := minus_descent ha hab hbc hr0 hs0 ht0 hr hs ht
  have hge : 1 ≤ extension (-1) a b c r s t := by omega
  have hb := ha.trans hab
  have hg := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 4*a*b)
  simpa only [mul_one] using hg.trans_lt hd

/-- The regular-extension bounds in He, Togbé and Ziegler, Lemma 2. -/
theorem plus_bounds {a b c r s t : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hr : r^2=a*b+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1) :
    4*a*b*c+c < extension 1 a b c r s t ∧ extension 1 a b c r s t < 4*a*b*c+4*c := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  refine ⟨plus_gt ha hb hc hr0 hs0 ht0 hr hs ht, ?_⟩
  let k := 2*a*b*c+3*c-a-b
  have hk : 0 < k := by
    have hpos : 0 ≤ 2*a*b*c := by positivity
    dsimp [k]
    omega
  have hr1 : 1 ≤ r := by
    by_contra! hh
    have hrz : r = 0 := by omega
    rw [hrz] at hr
    nlinarith only [hr, mul_pos ha hb]
  have hgap := triple_gap ha hab hbc hr0 hs0 ht0 hr hs ht
  have hbig := mul_le_mul_of_nonneg_right (by omega : (2:ℤ) ≤ c-a-b)
    (by positivity : 0 ≤ 8*a*b*c)
  have h1 : a*b ≤ a*b*c := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ c by omega)
      (by positivity : 0 ≤ a*b)
  have h2 : a*c ≤ a*b*c := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) (by positivity : 0 ≤ a*c)
    nlinarith only [h]
  have h3 : b*c ≤ a*b*c := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) (by positivity : 0 ≤ b*c)
    nlinarith only [h]
  have h4 : 1 ≤ a*b*c := by
    have h := mul_pos (mul_pos ha hb) hc
    omega
  have hx : 0 < (3*c-a-b)^2 := pow_pos (by omega) _
  have hdiff : k^2-(2*r*s*t)^2 =
      8*a*b*c*(c-a-b)+(3*c-a-b)^2-4*(a*b+a*c+b*c+1) := by
    rw [mul_pow,mul_pow,mul_pow,hr,hs,ht]
    dsimp [k]
    ring
  have hrst : 2*r*s*t < k := by
    by_contra! hh
    have hsq := mul_le_mul hh hh hk.le (by positivity : 0 ≤ 2*r*s*t)
    nlinarith only [hsq,hdiff,hbig,h1,h2,h3,h4,hx]
  unfold extension
  dsimp [k] at hrst
  nlinarith only [hrst]

/-- Compatibility of a new entry with the fixed pair (a,b), allowing zero as a seed. -/
def ExtendsPair (a b c : ℕ) : Prop := IsSquare (a*c+1) ∧ IsSquare (b*c+1)

/-- The regular forward extension on natural-number entries. -/
def regularSuccessor (a b c : ℕ) : ℕ :=
  a+b+c+2*a*b*c+2*Nat.sqrt (a*b+1)*Nat.sqrt (a*c+1)*Nat.sqrt (b*c+1)

private theorem sqrt_square_of_isSquare {n : ℕ} (h : IsSquare n) : (Nat.sqrt n)^2 = n := by
  obtain ⟨r, rfl⟩ := h
  rw [Nat.sqrt_eq, pow_two]

private theorem nat_descent {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr : IsSquare (a*b+1)) (hx : ExtendsPair a b c) :
    ∃ d < c, ExtendsPair a b d ∧ regularSuccessor a b d = c := by
  let r := Nat.sqrt (a*b+1)
  let s := Nat.sqrt (a*c+1)
  let t := Nat.sqrt (b*c+1)
  let D := extension (-1) a b c r s t
  let U := (r:ℤ)*s-(a:ℤ)*t
  let V := (r:ℤ)*t-(b:ℤ)*s
  have hr' : r^2=a*b+1 := sqrt_square_of_isSquare hr
  have hs' : s^2=a*c+1 := sqrt_square_of_isSquare hx.1
  have ht' : t^2=b*c+1 := sqrt_square_of_isSquare hx.2
  have H := descent_inverse (by exact_mod_cast ha : (0:ℤ)<a)
    (by exact_mod_cast hab : (a:ℤ)<b) (by exact_mod_cast hbc : (b:ℤ)<c)
    (by positivity : 0≤(r:ℤ)) (by positivity : 0≤(s:ℤ)) (by positivity : 0≤(t:ℤ))
    (by exact_mod_cast hr' : (r:ℤ)^2=(a:ℤ)*b+1)
    (by exact_mod_cast hs' : (s:ℤ)^2=(a:ℤ)*c+1)
    (by exact_mod_cast ht' : (t:ℤ)^2=(b:ℤ)*c+1)
  change 0 ≤ D ∧ 4*(a:ℤ)*b*D < c ∧ 0 < U ∧ 0 < V ∧
    U^2=(a:ℤ)*D+1 ∧ V^2=(b:ℤ)*D+1 ∧ extension 1 a b D r U V = c at H
  obtain ⟨hd0, hd, hu0, hv0, hu, hv, he⟩ := H
  let d := D.toNat
  let u := U.toNat
  let v := V.toNat
  have dcast : (d:ℤ)=D := Int.toNat_of_nonneg hd0
  have ucast : (u:ℤ)=U := Int.toNat_of_nonneg hu0.le
  have vcast : (v:ℤ)=V := Int.toNat_of_nonneg hv0.le
  have hab1 : (1:ℤ) ≤ 4*(a:ℤ)*b := by
    have ha' : 0<(a:ℤ) := by exact_mod_cast ha
    have hb' : 0<(b:ℤ) := by exact_mod_cast ha.trans hab
    have hp := mul_pos ha' hb'
    nlinarith
  have hDlt : D < (c:ℤ) := by
    have hm := mul_le_mul_of_nonneg_right hab1 hd0
    nlinarith only [hm,hd]
  have hlt : d < c := by
    exact_mod_cast (dcast.symm ▸ hDlt : (d:ℤ)<c)
  have hu' : u^2=a*d+1 := by
    have H : (u:ℤ)^2=(a:ℤ)*d+1 := by rw [ucast,dcast,hu]
    exact_mod_cast H
  have hv' : v^2=b*d+1 := by
    have H : (v:ℤ)^2=(b:ℤ)*d+1 := by rw [vcast,dcast,hv]
    exact_mod_cast H
  have huc : Nat.sqrt (a*d+1)=u := by rw [← hu', pow_two, Nat.sqrt_eq]
  have hvc : Nat.sqrt (b*d+1)=v := by rw [← hv', pow_two, Nat.sqrt_eq]
  refine ⟨d,hlt,⟨⟨u,by rw [← pow_two,hu']⟩,⟨v,by rw [← pow_two,hv']⟩⟩,?_⟩
  have hE : (regularSuccessor a b d : ℤ) = c := by
    unfold regularSuccessor
    rw [huc,hvc]
    push_cast
    change extension 1 a b d r u v = c
    rwa [dcast,ucast,vcast]
  exact_mod_cast hE

/-- All solutions for a fixed pair lie in regular forward orbits from a seed at most b. -/
theorem exists_regular_seed {a b c : ℕ} (ha : 0 < a) (hab : a < b)
    (hr : IsSquare (a*b+1)) (hx : ExtendsPair a b c) :
    ∃ d k : ℕ, d ≤ b ∧ ExtendsPair a b d ∧ (regularSuccessor a b)^[k] d = c := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases hcb : c ≤ b
    · exact ⟨c,0,hcb,hx,by simp⟩
    · obtain ⟨d,hd,hdExt,hstep⟩ := nat_descent ha hab (by omega) hr hx
      obtain ⟨seed,k,hseed,hseedExt,hiter⟩ := ih d hd hdExt
      refine ⟨seed,k+1,hseed,hseedExt,?_⟩
      rw [Function.iterate_succ_apply',hiter,hstep]

/-- Natural-number form of the gap for three compatible positive entries. -/
theorem nat_triple_gap {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr : IsSquare (a*b+1)) (hx : ExtendsPair a b c) :
    a+b+2*Nat.sqrt (a*b+1) ≤ c := by
  have hr' := sqrt_square_of_isSquare hr
  have hs' := sqrt_square_of_isSquare hx.1
  have ht' := sqrt_square_of_isSquare hx.2
  have H := triple_gap (by exact_mod_cast ha : (0:ℤ)<a)
    (by exact_mod_cast hab : (a:ℤ)<b) (by exact_mod_cast hbc : (b:ℤ)<c)
    (by positivity : 0≤(Nat.sqrt (a*b+1):ℤ))
    (by positivity : 0≤(Nat.sqrt (a*c+1):ℤ))
    (by positivity : 0≤(Nat.sqrt (b*c+1):ℤ))
    (by exact_mod_cast hr' : (Nat.sqrt (a*b+1):ℤ)^2=(a:ℤ)*b+1)
    (by exact_mod_cast hs' : (Nat.sqrt (a*c+1):ℤ)^2=(a:ℤ)*c+1)
    (by exact_mod_cast ht' : (Nat.sqrt (b*c+1):ℤ)^2=(b:ℤ)*c+1)
  exact_mod_cast H


private theorem regularSuccessor_squares {a b c : ℕ}
    (hr : IsSquare (a*b+1)) (hx : ExtendsPair a b c) :
    (a*Nat.sqrt (b*c+1)+Nat.sqrt (a*b+1)*Nat.sqrt (a*c+1))^2
      = a*regularSuccessor a b c+1 ∧
    (b*Nat.sqrt (a*c+1)+Nat.sqrt (a*b+1)*Nat.sqrt (b*c+1))^2
      = b*regularSuccessor a b c+1 := by
  let r := Nat.sqrt (a*b+1)
  let s := Nat.sqrt (a*c+1)
  let t := Nat.sqrt (b*c+1)
  have hr' : r^2=a*b+1 := sqrt_square_of_isSquare hr
  have hs' : s^2=a*c+1 := sqrt_square_of_isSquare hx.1
  have ht' : t^2=b*c+1 := sqrt_square_of_isSquare hx.2
  obtain ⟨ha,hb,_⟩ := extension_squares
    (by exact_mod_cast hr' : (r:ℤ)^2=(a:ℤ)*b+1)
    (by exact_mod_cast hs' : (s:ℤ)^2=(a:ℤ)*c+1)
    (by exact_mod_cast ht' : (t:ℤ)^2=(b:ℤ)*c+1) (by decide : (1:ℤ)^2=1)
  let u := a*t+r*s
  let v := b*s+r*t
  have hu : u^2=a*regularSuccessor a b c+1 := by
    have H : (u:ℤ)^2=(a:ℤ)*(regularSuccessor a b c:ℤ)+1 := by
      unfold regularSuccessor
      push_cast
      change ((a:ℤ)*t+(r:ℤ)*s)^2=(a:ℤ)*extension 1 a b c r s t+1
      simpa only [one_mul] using ha
    exact_mod_cast H
  have hv : v^2=b*regularSuccessor a b c+1 := by
    have H : (v:ℤ)^2=(b:ℤ)*(regularSuccessor a b c:ℤ)+1 := by
      unfold regularSuccessor
      push_cast
      change ((b:ℤ)*s+(r:ℤ)*t)^2=(b:ℤ)*extension 1 a b c r s t+1
      simpa only [one_mul] using hb
    exact_mod_cast H
  exact ⟨hu,hv⟩

/-- Compatibility with the pair is preserved by the forward extension. -/
theorem regularSuccessor_extendsPair {a b c : ℕ}
    (hr : IsSquare (a*b+1)) (hx : ExtendsPair a b c) :
    ExtendsPair a b (regularSuccessor a b c) := by
  obtain ⟨hu,hv⟩ := regularSuccessor_squares hr hx
  exact ⟨⟨_,(by simpa only [pow_two] using hu.symm)⟩,
    ⟨_,(by simpa only [pow_two] using hv.symm)⟩⟩

private theorem forward_then_minus {a b c r s t : ℤ}
    (hr : r^2=a*b+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1) :
    extension (-1) a b (extension 1 a b c r s t) r (a*t+r*s) (b*s+r*t) = c := by
  let d := extension 1 a b c r s t
  change extension (-1) a b d r (a*t+r*s) (b*s+r*t) = c
  calc
    _ = a+b+(1+2*a*b)*d-2*r*((r^2+a*b)*s*t+r*b*s^2+r*a*t^2) := by
      unfold extension
      ring
    _ = c := by
      rw [hr,hs,ht]
      dsimp [d]
      unfold extension
      ring_nf
      rw [hr]
      ring

/-- The forward iterates obey an affine second-order recurrence. -/
theorem regularSuccessor_recurrence {a b c : ℕ}
    (hr : IsSquare (a*b+1)) (hx : ExtendsPair a b c) :
    let d := regularSuccessor a b c
    c + regularSuccessor a b d = 2*(a+b+d+2*a*b*d) := by
  dsimp only
  let d := regularSuccessor a b c
  change c + regularSuccessor a b d = 2*(a+b+d+2*a*b*d)
  let r := Nat.sqrt (a*b+1)
  let s := Nat.sqrt (a*c+1)
  let t := Nat.sqrt (b*c+1)
  let u := a*t+r*s
  let v := b*s+r*t
  have hr' : r^2=a*b+1 := sqrt_square_of_isSquare hr
  have hs' : s^2=a*c+1 := sqrt_square_of_isSquare hx.1
  have ht' : t^2=b*c+1 := sqrt_square_of_isSquare hx.2
  obtain ⟨hu,hv⟩ := regularSuccessor_squares hr hx
  change u^2=a*d+1 at hu
  change v^2=b*d+1 at hv
  have huc : Nat.sqrt (a*d+1)=u := by rw [←hu,pow_two,Nat.sqrt_eq]
  have hvc : Nat.sqrt (b*d+1)=v := by rw [←hv,pow_two,Nat.sqrt_eq]
  have hDcast : (d:ℤ) = extension 1 a b c r s t := by
    unfold d regularSuccessor extension
    push_cast
    ring
  have hD : extension (-1) a b d r u v = c := by
    rw [hDcast]
    have H := forward_then_minus
      (by exact_mod_cast hr' : (r:ℤ)^2=(a:ℤ)*b+1)
      (by exact_mod_cast hs' : (s:ℤ)^2=(a:ℤ)*c+1)
      (by exact_mod_cast ht' : (t:ℤ)^2=(b:ℤ)*c+1)
    simpa only [u,v,Nat.cast_add,Nat.cast_mul] using H
  have hE : (regularSuccessor a b d : ℤ) = extension 1 a b d r u v := by
    unfold regularSuccessor extension
    rw [huc,hvc]
    push_cast
    ring
  have H : (c:ℤ)+(regularSuccessor a b d:ℤ)=2*((a:ℤ)+b+d+2*a*b*d) := by
    rw [hE,←hD]
    unfold extension
    ring
  exact_mod_cast H

/-- All entries compatible with a fixed pair are exactly the finitely seeded forward orbits. -/
theorem extendsPair_iff_regular_seed {a b c : ℕ} (ha : 0 < a) (hab : a < b)
    (hr : IsSquare (a*b+1)) :
    ExtendsPair a b c ↔
      ∃ d k : ℕ, d ≤ b ∧ ExtendsPair a b d ∧ (regularSuccessor a b)^[k] d = c := by
  refine ⟨exists_regular_seed ha hab hr, ?_⟩
  rintro ⟨d,k,_,hd,rfl⟩
  induction k with
  | zero => simpa using hd
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact regularSuccessor_extendsPair hr ih

private theorem not_square_between_squares {n k : ℕ} (hlo : k*k<n)
    (hhi : n<(k+1)*(k+1)) : ¬ IsSquare n := by
  rintro ⟨r,rfl⟩
  by_cases h : r ≤ k
  · exact (not_lt_of_ge (Nat.mul_le_mul h h)) hlo
  · have h' : k+1 ≤ r := by omega
    exact (not_lt_of_ge (Nat.mul_le_mul h' h')) hhi

/-- The pair (1,3) has only the zero seed. -/
theorem one_three_single_orbit (c : ℕ) :
    ExtendsPair 1 3 c ↔ ∃ k : ℕ, (regularSuccessor 1 3)^[k] 0 = c := by
  have hr : IsSquare ((1:ℕ)*3+1) := ⟨2, rfl⟩
  rw [extendsPair_iff_regular_seed (by decide : 0 < 1) (by decide : 1 < 3) hr]
  constructor
  · rintro ⟨d,k,hle,he,hk⟩
    have hz : d=0 := by
      unfold ExtendsPair at he
      interval_cases d
      · rfl
      · exact (not_square_between_squares (k := 1) (by decide) (by decide)) he.1 |>.elim
      · exact (not_square_between_squares (k := 1) (by decide) (by decide)) he.1 |>.elim
      · exact (not_square_between_squares (k := 3) (by decide) (by decide)) he.2 |>.elim
    subst d
    exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨0,k,by decide,⟨⟨1,rfl⟩,⟨1,rfl⟩⟩,hk⟩

#print axioms triple_gap
#print axioms minus_descent
#print axioms regular_relation_iff_plus
#print axioms descent_inverse
#print axioms gap_equality_iff_zero
#print axioms exists_regular_seed
#print axioms nat_triple_gap
#print axioms extendsPair_iff_regular_seed
#print axioms one_three_single_orbit
#print axioms regularSuccessor_recurrence
#print axioms c_eq_euler_or_gt_four_ab
#print axioms plus_bounds

end DiophantineRegularDescent


namespace DiophantineRegularDescent

/-- The regularity equation for the four natural entries, interpreted over ℤ. -/
def RegularFour (a b c d : ℕ) : Prop :=
  ((a:ℤ)+b-c-d)^2 = 4*((a:ℤ)*b+1)*((c:ℤ)*d+1)

private theorem regular_four_eq_successor {a b c d : ℕ} (ha : 0 < a) (hab : a<b)
    (hbc : b<c) (hcd : c<d) (hr : IsSquare (a*b+1)) (h : ExtendsPair a b c)
    (hreg : RegularFour a b c d) : d = regularSuccessor a b c := by
  let r := Nat.sqrt (a*b+1)
  let s := Nat.sqrt (a*c+1)
  let t := Nat.sqrt (b*c+1)
  have hr' : r^2=a*b+1 := sqrt_square_of_isSquare hr
  have hs' : s^2=a*c+1 := sqrt_square_of_isSquare h.1
  have ht' : t^2=b*c+1 := sqrt_square_of_isSquare h.2
  have H := (regular_relation_iff_plus (by exact_mod_cast ha : (0:ℤ)<a)
      (by exact_mod_cast hab : (a:ℤ)<b) (by exact_mod_cast hbc : (b:ℤ)<c)
      (by exact_mod_cast hcd : (c:ℤ)<d)
      (by positivity : 0≤(r:ℤ)) (by positivity : 0≤(s:ℤ)) (by positivity : 0≤(t:ℤ))
      (by exact_mod_cast hr' : (r:ℤ)^2=(a:ℤ)*b+1)
      (by exact_mod_cast hs' : (s:ℤ)^2=(a:ℤ)*c+1)
      (by exact_mod_cast ht' : (t:ℤ)^2=(b:ℤ)*c+1)).mp hreg
  exact_mod_cast (show (d:ℤ) = (regularSuccessor a b c:ℤ) from by
    unfold regularSuccessor extension at *
    push_cast
    simpa only [one_mul, mul_one] using H)

open OMA.S_oeis_a030063 in
/-- Every hypothetical canonical quintuple contains an irregular quadruple. -/
theorem quintuple_has_irregular_four {S : Finset ℕ} (hS : IsDiophantineFiveTuple S) :
    ∃ a b c d : ℕ, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧
      a < b ∧ b < c ∧ c < d ∧ ¬ RegularFour a b c d := by
  let f := S.orderEmbOfFin hS.1
  let a := f 0
  let b := f 1
  let c := f 2
  let d := f 3
  let e := f 4
  have hmem (i : Fin 5) : f i ∈ S := S.orderEmbOfFin_mem hS.1 i
  have ha : 0<a := hS.2.1 a (hmem 0)
  have hab : a<b := f.strictMono (by decide : (0:Fin 5)<1)
  have hbc : b<c := f.strictMono (by decide : (1:Fin 5)<2)
  have hcd : c<d := f.strictMono (by decide : (2:Fin 5)<3)
  have hde : d<e := f.strictMono (by decide : (3:Fin 5)<4)
  have hr : IsSquare (a*b+1) := hS.2.2 a (hmem 0) b (hmem 1) hab.ne
  have hpair : ExtendsPair a b c :=
    ⟨hS.2.2 a (hmem 0) c (hmem 2) (hab.trans hbc).ne,
      hS.2.2 b (hmem 1) c (hmem 2) hbc.ne⟩
  by_cases hd : RegularFour a b c d
  · have he : ¬ RegularFour a b c e := by
      intro he
      have hd' := regular_four_eq_successor ha hab hbc hcd hr hpair hd
      have he' := regular_four_eq_successor ha hab hbc (hcd.trans hde) hr hpair he
      exact hde.ne (hd'.trans he'.symm)
    exact ⟨a,b,c,e,hmem 0,hmem 1,hmem 2,hmem 4,hab,hbc,hcd.trans hde,he⟩
  · exact ⟨a,b,c,d,hmem 0,hmem 1,hmem 2,hmem 3,hab,hbc,hcd,hd⟩

#print axioms quintuple_has_irregular_four

end DiophantineRegularDescent
