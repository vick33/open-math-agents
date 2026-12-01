import Mathlib
open Finset

namespace OMA.AlmostPrimeGap

def omegaCount (x : ℕ) := x.primeFactorsList.length

theorem count_mul {u v : ℕ} (hu : 0<u) (hv : 0<v) :
    omegaCount (u*v)=omegaCount u+omegaCount v := by
  simpa [omegaCount] using (Nat.perm_primeFactorsList_mul hu.ne' hv.ne').length_eq

theorem count_prime_mul {p t : ℕ} (hp : p.Prime) (ht : 0<t) :
    omegaCount (p*t)=omegaCount t+1 := by
  rw [count_mul hp.pos ht]
  simp [omegaCount,Nat.primeFactorsList_prime hp,Nat.add_comm]

def Gap (k n m : ℕ) : Prop :=
  omegaCount m=k ∧ omegaCount (m+n)=k ∧ ∀t,m<t → t < m+n → omegaCount t≠k

theorem divided_interval {p x n k : ℕ} (hp : p.Prime) (hx : 0<x) (px : p∣x)
    (H₀ : omegaCount x=k+1) (H₁ : omegaCount (x+p*n)=k+1)
    (hi : ∀y, x<y → y<x+p*n → p∣y → omegaCount y≠k+1) :
    ∃ m, p*m=x ∧ Gap k n m := by
  obtain ⟨m,rfl⟩ := px
  have hm : 0 < m := by by_contra! h;simp [Nat.eq_zero_of_le_zero h] at hx
  have h0 := count_prime_mul hp hm
  have h1 := count_prime_mul hp (show 0 < m+n by omega)
  rw [Nat.mul_add] at h1
  refine ⟨m,rfl,by omega,by omega,?_⟩
  intro t ht hb hk
  have ht' := count_prime_mul hp (show 0<t by omega)
  have hab := hi (p*t) (Nat.mul_lt_mul_of_pos_left ht hp.pos)
    (by simpa [Nat.mul_add] using Nat.mul_lt_mul_of_pos_left hb hp.pos) (dvd_mul_right _ _)
  omega

/-- Among at least two active sites x, x+2n, x+5n, a neighboring pair of
active sites on the common numerator line gives an actual gap n after
division by 2, 3 or 5. This includes the case 5 divides 2n. -/
theorem protected_triangle (x n k : ℕ) (hx : 0<x) (hn : 0<n)
    (p2 : 2∣x) (p3 : 3∣x+2*n) (p5 : 5∣x)
    (pairs : (omegaCount x=k+1 ∧ omegaCount (x+2*n)=k+1) ∨
      (omegaCount x=k+1 ∧ omegaCount (x+5*n)=k+1) ∨
      (omegaCount (x+2*n)=k+1 ∧ omegaCount (x+5*n)=k+1))
    (protect : ∀y, x<y → y<x+5*n → y≠x+2*n → omegaCount y≠k+1) :
    ∃ m, x ≤ 5*m ∧ Gap k n m := by
  have left (h0 : omegaCount x=k+1) (h1 : omegaCount (x+2*n)=k+1) :
      ∃ m,x ≤ 5*m ∧ Gap k n m := by
    obtain ⟨m,hm,hg⟩ := divided_interval Nat.prime_two hx p2 h0 h1
      (fun y hy hb _ => protect y hy (by omega) (by omega))
    exact ⟨m,by omega,hg⟩
  have right (h0 : omegaCount (x+2*n)=k+1) (h1 : omegaCount (x+5*n)=k+1) :
      ∃ m,x ≤ 5*m ∧ Gap k n m := by
    have eq : x+2*n+3*n=x+5*n := by omega
    obtain ⟨m,hm,hg⟩ := divided_interval (show Nat.Prime 3 by decide) (by omega) p3 h0 (eq ▸ h1)
      (fun y hy hb _ => protect y (by omega) (by omega) (by omega))
    exact ⟨m,by omega,hg⟩
  rcases pairs with h|h|h
  · exact left h.1 h.2
  · by_cases mid : omegaCount (x+2*n)=k+1
    · exact left h.1 mid
    · obtain ⟨m,hm,hg⟩ := divided_interval (show Nat.Prime 5 by decide) hx p5 h.1 h.2
        (fun y hy hb _ => by by_cases e:y=x+2*n;exact e ▸ mid;exact protect y hy hb e)
      exact ⟨m,by omega,hg⟩
  · exact right h.1 h.2

end OMA.AlmostPrimeGap
namespace OMA.AlmostPrimeGap

/-- Select a low-prime residue by a bounded table, then transport it from
the residue of n to n. -/
private theorem localSeed (m p d n : ℕ) (hm : 0 < m) (pd : p∣m)
    (test : ∀u : Fin m, ∃r : Fin m, p∣r.val+d*u.val ∧
       ∀ z∈({0,2,5}:Finset ℕ), ¬m∣r.val+z*u.val) :
    ∃ r : ℕ, p∣r+d*n ∧ ∀ z∈({0,2,5}:Finset ℕ), ¬m∣r+z*n := by
  obtain ⟨r,hp,hn⟩ := test ⟨n%m,Nat.mod_lt _ hm⟩
  have hh (t) : r.val+t*(n%m) ≡ r.val+t*n [MOD m] :=
    ((Nat.mod_modEq _ _).mul_left t).add_left r.val
  exact ⟨_,((hh d).dvd_iff pd).mp hp,fun z hz h => hn z hz (((hh z).dvd_iff (dvd_refl _)).mpr h)⟩

theorem small_seed (n : ℕ) : ∃ c : ℕ,
    2∣c ∧ 3∣c+2*n ∧ 5∣c ∧ ∀z∈({0,2,5}:Finset ℕ),
      ¬8∣c+z*n ∧ ¬9∣c+z*n ∧ ¬25∣c+z*n := by
  obtain ⟨a,ha,ha'⟩ := localSeed 8 2 0 n (by decide) (by decide) (by decide +kernel)
  obtain ⟨b,hb,hb'⟩ := localSeed 9 3 2 n (by decide) (by decide) (by decide +kernel)
  obtain ⟨c,hc,hc'⟩ := localSeed 25 5 0 n (by decide) (by decide) (by decide +kernel)
  let t := Nat.chineseRemainder (by decide : Nat.Coprime 8 9) a b
  let v := Nat.chineseRemainder (by decide : Nat.Coprime 72 25) t.val c
  have va := (v.property.1.of_dvd (by decide : 8∣72)).trans t.property.1
  have vb := (v.property.1.of_dvd (by decide : 9∣72)).trans t.property.2
  have vc := v.property.2
  refine ⟨v.val,(va.dvd_iff (by decide : 2∣8)).mpr (by simpa using ha),
    ((vb.add_right (2*n)).dvd_iff (by decide : 3∣9)).mpr hb,
    (vc.dvd_iff (by decide : 5∣25)).mpr (by simpa using hc),?_⟩
  intro z hz
  exact ⟨fun h => ha' z hz (((va.add_right _).dvd_iff (dvd_refl _)).mp h),
    fun h => hb' z hz (((vb.add_right _).dvd_iff (dvd_refl _)).mp h),
    fun h => hc' z hz (((vc.add_right _).dvd_iff (dvd_refl _)).mp h)⟩

private theorem core_divides_sixty {g : ℕ} (hg : g∣1800)
    (a : ¬8∣g) (b : ¬9∣g) (c : ¬25∣g) : g∣60 := by
  have tbl : ∀r : Fin 1801, r.val∣1800 → ¬8∣r.val → ¬9∣r.val → ¬25∣r.val → r.val∣60 := by
    decide +kernel
  exact tbl ⟨g,by have := Nat.le_of_dvd (show 0<1800 by decide) hg;omega⟩ hg a b c

theorem count_dvd {a b : ℕ} (bpos : 0<b) (hd : a∣b) : omegaCount a ≤ omegaCount b := by
  obtain ⟨v,rfl⟩ := hd
  rw [count_mul (Nat.pos_of_mul_pos_right bpos) (Nat.pos_of_mul_pos_left bpos)]
  omega

theorem low_core (x : ℕ) (a : ¬8∣x) (b : ¬9∣x) (c : ¬25∣x) :
    ∃ g, g∣60 ∧ g∣x ∧ omegaCount g ≤ 4 ∧ (x/g).Coprime 30 := by
  let g := x.gcd 1800
  have gx : g∣x := Nat.gcd_dvd_left _ _
  have gD : g∣1800 := Nat.gcd_dvd_right _ _
  have g60 : g∣60 := core_divides_sixty gD (fun h => a (h.trans gx))
    (fun h => b (h.trans gx)) (fun h => c (h.trans gx))
  have g30 : 30∣1800/g := (Nat.dvd_div_iff_mul_dvd gD).mpr (by
    obtain ⟨w,hw⟩ := g60
    refine ⟨w,?_⟩
    calc 1800=30*60 := by decide
         _ = _ := by rw [hw];ring)
  have hc : (x/g).Coprime (1800/g) := Nat.gcd_div_gcd_div_gcd_of_pos_right (by decide : 0<1800)
  have h60 : omegaCount 60=4 := by
    change (Nat.primeFactorsList 60).length=4
    decide +kernel
  exact ⟨g,g60,gx,by rw [←h60];exact count_dvd (by decide) g60,hc.of_dvd_right g30⟩

end OMA.AlmostPrimeGap
namespace OMA.AlmostPrimeGap
theorem large_primes (s:ℕ) : ∃ q:ℕ→ℕ, StrictMono q ∧ (∀ j, (q j).Prime) ∧ ∀ j,s+6<q j := by
  let q (j:ℕ) := Nat.nth Nat.Prime (s+7+j)
  have he : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  refine ⟨q,fun i j h => (Nat.nth_lt_nth he).mpr (by omega),fun j => ?_,fun j => ?_⟩
  · exact Nat.nth_mem_of_infinite he _
  · dsimp [q]
    have h := Nat.le_nth (p:=Nat.Prime) (n:=s+7+j) (fun hf => False.elim (he hf))
    omega

theorem assemble (s c P₀ e : ℕ) (p₀ : 0<P₀) (e0 : 0<e) (q W : ℕ→ℕ)
    (qi : Function.Injective q) (qp : ∀j,(q j).Prime) (hq : ∀j,s+6<q j)
    (hq0 : ∀j,P₀.Coprime (q j)) :
    ∃ D R : ℕ, 0<D ∧ P₀∣D ∧ R ≡ c [MOD P₀] ∧
      (∀ j ≤ s, q j^e ∣ D ∧ R+j ≡ W j [MOD q j^e]) ∧
      (∀ p, p.Prime → p∣D → p∣P₀ ∨ ∃ j ≤ s, p=q j) := by
  let I := range (s+1)
  let P := ∏ j ∈ I, q j^e
  have cop (i j : ℕ) (hij : i≠j) : (q i^e).Coprime (q j^e) :=
    (((Nat.coprime_primes (qp i) (qp j)).mpr (qi.ne hij)).pow_left e).pow_right e
  let r (j : ℕ) := W j + q j^e - j
  let z := Nat.chineseRemainderOfFinset r (fun j => q j^e) I
    (fun j _ => pow_ne_zero _ (qp j).ne_zero) (fun i _ j _ hij => cop i j hij)
  have hP : Nat.Coprime P₀ P := Nat.coprime_prod_right_iff.mpr (fun j _ => (hq0 j).pow_right e)
  let R := Nat.chineseRemainder hP c z.val
  have ppos : 0<P := Finset.prod_pos (fun j _ => pow_pos (qp j).pos e)
  refine ⟨P₀*P,R.val,by positivity,dvd_mul_right _ _,R.property.1,?_,?_⟩
  · intro j hj
    have hjm : j∈I := mem_range.mpr (by omega)
    have div : q j^e∣P := Finset.dvd_prod_of_mem _ hjm
    have hl := ((R.property.2.of_dvd div).trans (z.property j hjm)).add_right j
    have hle : j ≤ W j + q j^e := by
      have h' := hq j
      have hp := Nat.le_self_pow (a:=q j) (n:=e) e0.ne'
      omega
    refine ⟨div.trans (dvd_mul_left _ _),?_⟩
    simpa [r,Nat.sub_add_cancel hle,Nat.ModEq] using hl
  · intro p hp h
    rcases hp.dvd_mul.mp h with h | h
    · exact Or.inl h
    · obtain ⟨j,hj,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
      exact Or.inr ⟨j,by have := mem_range.mp hj;omega,
        (Nat.prime_dvd_prime_iff_eq hp (qp j)).mp (hp.dvd_of_dvd_pow hdiv)⟩

theorem shift_surjective {p D : ℕ} (hp : p.Prime) (hd : ¬p∣D) (R v : ℕ) :
    ∃ t, D*t+R ≡ v [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have hD : (D : ZMod p)≠0 := by simpa [ZMod.natCast_eq_zero_iff] using hd
  let t : ZMod p := ((v:ZMod p)-(R:ZMod p))/(D:ZMod p)
  refine ⟨t.val,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [t]
  field_simp
  ring

/-- Select a residue avoiding three specified shifts once the modulus exceeds three. -/
theorem avoid_three (p : ℕ) (hp : 3<p) (h : Fin 3 → ℕ) :
    ∃ r : ℕ, ∀ i, ¬p∣r+h i := by
  let : NeZero p := ⟨by omega⟩
  let B : Finset (ZMod p) := univ.image (fun i : Fin 3 => -(h i : ZMod p))
  have hc : B.card < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    have := card_image_le (s:=univ) (f:=fun i : Fin 3 => -(h i : ZMod p))
    simp only [card_univ,Fintype.card_fin] at this
    exact this.trans_lt hp
  have hev : ∃ z, z∉B := by
    by_contra! he
    have hb : B=univ := eq_univ_of_forall he
    simp [hb] at hc
  obtain ⟨z,hz⟩ := hev
  refine ⟨z.val,?_⟩
  intro i hi
  have hh : ((z.val+h i : ℕ):ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hi
  rw [Nat.cast_add,ZMod.natCast_zmod_val] at hh
  exact hz (mem_image.mpr ⟨i,mem_univ _,(eq_neg_of_add_eq_zero_left hh).symm⟩)

end OMA.AlmostPrimeGap
namespace OMA.AlmostPrimeGap

theorem transfer_core {x y g : ℕ} (h : x ≡ y [MOD 1800]) (g60 : g∣60) (gy : g∣y)
    (hy : (y/g).Coprime 30) : g∣x ∧ (x/g).Coprime 30 := by
  have gd : g∣1800 := g60.trans (by decide)
  have gx := (h.dvd_iff gd).mpr gy
  refine ⟨gx,Nat.coprime_of_dvd ?_⟩
  intro p hp hx h30
  have pd : p*g∣1800 := by
    have := Nat.mul_dvd_mul h30 g60
    exact this
  have hpx : p*g∣x := by simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd gx).mp hx
  have hpy := (h.dvd_iff pd).mp hpx
  have hq : p∣y/g := (Nat.dvd_div_iff_mul_dvd gy).mpr (by simpa [Nat.mul_comm] using hpy)
  exact (hp.coprime_iff_not_dvd.mp (hy.symm.of_dvd_left h30)) hq

theorem avoid_other {q R t j k s : ℕ} (hr : R+j ≡ t [MOD q])
    (tval : t=0 ∨ t=s+2) (hq : 2*s+3<q) (hj : j ≤ s) (hk:k ≤ s) (ne:j≠k) :
    ¬q∣R+k := by
  intro hd
  have h1 := hr.add_right k
  have h2 := (Nat.modEq_zero_iff_dvd.mpr hd).add_right j
  have hh : t+k ≡ j [MOD q] := calc
    t+k ≡ R+j+k [MOD q] := h1.symm
    _ = R+k+j := by omega
    _ ≡ j [MOD q] := by simpa using h2
  change (t+k)%q=j%q at hh
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hh
  omega

theorem prime_pow_exact {q R j t w B : ℕ} (hq : q.Prime) (hw : ¬q∣w) (tb : t<B)
    (h : R+j ≡ q^t*w [MOD q^B]) : q^t∣R+j ∧ ¬q^(t+1)∣R+j := by
  refine ⟨(h.dvd_iff (pow_dvd_pow q tb.le)).mpr (dvd_mul_right _ _),?_⟩
  intro hd
  have tt := (h.dvd_iff (pow_dvd_pow q tb)).mp hd
  rw [pow_succ] at tt
  exact hw ((Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos _) tt))

theorem count_prime_pow {q : ℕ} (hq : q.Prime) (e : ℕ) : omegaCount (q^e)=e := by
  simp [omegaCount,hq.primeFactorsList_pow]

end OMA.AlmostPrimeGap
namespace OMA.AlmostPrimeGap

/-- All marked offsets have prescribed multiplicity after their fixed factor
is removed, uniformly along one arithmetic progression. Every other offset
has at least K+2 prime factors. -/
theorem weighted_certificate (s c K : ℕ) (hK : 5 ≤ K) (A : Finset ℕ)
    (bound : ∀j∈A,j ≤ s)
    (small : ∀j∈A, ¬8∣c+j ∧ ¬9∣c+j ∧ ¬25∣c+j) :
    ∃ D R : ℕ, ∃ E : ℕ → ℕ, 0<D ∧ 1800∣D ∧ R ≡ c [MOD 1800] ∧
      (∀ j∈A, omegaCount (E j)=K-1 ∧ E j∣D ∧ E j∣R+j ∧
        ∀p, p.Prime → p∣D → ¬p∣(R+j)/E j) ∧
      (∀ j ≤ s, j∉A → ∃ q, q.Prime ∧ q^(K+2)∣D ∧ q^(K+2)∣R+j) := by
  classical
  have gs (j:ℕ) : ∃g, j∈A → g∣60 ∧ g∣c+j ∧ omegaCount g ≤ 4 ∧ ((c+j)/g).Coprime 30 := by
    by_cases hj : j∈A
    · obtain ⟨g,hg⟩ := low_core (c+j) (small j hj).1 (small j hj).2.1 (small j hj).2.2
      exact ⟨g,fun _ => hg⟩
    · exact ⟨1,fun h => False.elim (hj h)⟩
  choose g gv using gs
  let w (j:ℕ) := K-1-omegaCount (g j)
  obtain ⟨q,qi,qp,qbig⟩ := large_primes (2*s+1800)
  have qc (j:ℕ) : Nat.Coprime 1800 (q j) := by
    apply Nat.Coprime.symm
    apply (qp j).coprime_iff_not_dvd.mpr
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := qbig j;omega)
  let W (j:ℕ) := if j∈A then q j^(w j)*(s+2) else 0
  obtain ⟨D,R,hD,Pd,rc,res,primes⟩ := assemble s c 1800 (K+2) (by decide) (by omega)
    q W qi.injective qp (fun j => by have := qbig j;omega) qc
  let E (j:ℕ) := g j * q j^(w j)
  have ew (j:ℕ) : w j < K+2 := by dsimp [w];omega
  have away {i j:ℕ} (hi : i ≤ s) (hj : j ≤ s) (ne : i≠j) : ¬q i∣R+j := by
    have rr := (res i hi).2.of_dvd (dvd_pow_self (q i) (by omega : K+2≠0))
    have hh : W i ≡ 0 [MOD q i] ∨ W i = s+2 := by
      by_cases ia : i∈A
      · simp only [W,if_pos ia]
        by_cases zw : w i=0
        · exact Or.inr (by simp [zw])
        · exact Or.inl (Nat.modEq_zero_iff_dvd.mpr
            (dvd_mul_of_dvd_left (dvd_pow_self _ zw) _))
      · exact Or.inl (by simp only [W,if_neg ia]; rfl)
    rcases hh with hh|hh
    · exact avoid_other (rr.trans hh) (Or.inl rfl) (by have := qbig i;omega) hi hj ne
    · rw [hh] at rr
      exact avoid_other rr (Or.inr rfl) (by have := qbig i;omega) hi hj ne
  refine ⟨D,R,E,hD,Pd,rc,?_,?_⟩
  · intro j hj
    obtain ⟨g60,gc,gw,gcop⟩ := gv j hj
    have gj : 0<g j := Nat.pos_of_dvd_of_pos g60 (by decide)
    obtain ⟨gx,gxc⟩ := transfer_core (rc.add_right j) g60 gc gcop
    have hr := (res j (bound j hj)).2
    simp only [W,if_pos hj] at hr
    obtain ⟨qx,qx'⟩ := prime_pow_exact (qp j)
      (Nat.not_dvd_of_pos_of_lt (by omega : 0<s+2) (by have := qbig j;omega)) (ew j) hr
    have gcq : (g j).Coprime (q j^(w j)) := by
      exact ((qc j).of_dvd_left (g60.trans (by decide))).pow_right _
    have epD : E j∣D := gcq.mul_dvd_of_dvd_of_dvd
      (g60.trans ((by decide : 60∣1800).trans Pd))
      ((pow_dvd_pow _ (ew j).le).trans (res j (bound j hj)).1)
    have epX : E j∣R+j := gcq.mul_dvd_of_dvd_of_dvd gx qx
    refine ⟨?_,epD,epX,?_⟩
    · change omegaCount (g j*q j^w j)=K-1
      rw [count_mul gj (pow_pos (qp j).pos _),count_prime_pow (qp j)]
      dsimp [w]
      omega
    · intro p hp hpd hx
      have hh := (Nat.dvd_div_iff_mul_dvd epX).mp hx
      have hpX : p∣R+j := (dvd_mul_left p (E j)).trans hh
      rcases primes p hp hpd with pl|⟨i,hi,rfl⟩
      · have p30 : p∣30 := by
          exact hp.dvd_of_dvd_pow (pl.trans (by decide : 1800∣30^3))
        have hgpx : g j*p∣R+j :=
          (Nat.mul_dvd_mul (dvd_mul_right (g j) _) (dvd_refl p)).trans hh
        exact (hp.coprime_iff_not_dvd.mp (gxc.symm.of_dvd_left p30))
          ((Nat.dvd_div_iff_mul_dvd gx).mpr hgpx)
      · by_cases eq : i=j
        · subst i
          apply qx'
          rw [pow_succ]
          exact (Nat.mul_dvd_mul (dvd_mul_left (q j^w j) (g j)) (dvd_refl (q j))).trans hh
        · exact away hi (bound j hj) eq hpX
  · intro j hj hja
    have hh := (res j hj).2
    simp only [W,if_neg hja] at hh
    exact ⟨q j,qp j,(res j hj).1,Nat.modEq_zero_iff_dvd.mp hh⟩

end OMA.AlmostPrimeGap
namespace OMA.AlmostPrimeGap

/-- Only external analytic input: the (weakened) GGPY two-out-of-three
semiprime theorem for an admissible triple of distinct primitive affine forms. -/
def GGPY : Prop := ∀ U V : Fin 3 → ℕ,
    (∀ i, 0<U i) → (∀ i, 0<V i) →
    (∀ i j, i≠j → U i*V j≠U j*V i) →
    (∀ p, p.Prime → ∃ t, ∀ i, ¬p∣U i*t+V i) →
    ∀ B, ∃ t≥B, ∃ i j : Fin 3, i≠j ∧
      (U i*t+V i).primeFactorsList.length=2 ∧
      (U j*t+V j).primeFactorsList.length=2

private theorem two_sites (x n k : ℕ) {i j : Fin 3} (hne : i≠j)
    (hi : omegaCount (x+ ![0,2*n,5*n] i)=k+1)
    (hj : omegaCount (x+ ![0,2*n,5*n] j)=k+1) :
   (omegaCount x=k+1 ∧ omegaCount (x+2*n)=k+1) ∨
   (omegaCount x=k+1 ∧ omegaCount (x+5*n)=k+1) ∨
   (omegaCount (x+2*n)=k+1 ∧ omegaCount (x+5*n)=k+1) := by
  fin_cases i <;> fin_cases j <;> simp at * <;> tauto

/-- Every positive distance occurs arbitrarily far out between consecutive
integers with exactly k prime factors, counted with multiplicity, for k≥5.
The only external theorem is the above published semiprime sieve bound. -/
theorem every_gap_recurs (gg : GGPY) (k n : ℕ) (hk : 5 ≤ k) (hn : 0<n) :
    ∀M,∃m ≥ M, Gap k n m := by
  let h : Fin 3 → ℕ := ![0,2*n,5*n]
  have hi : Function.Injective h := by
    intro i j hh
    fin_cases i <;> fin_cases j <;> simp [h] at * <;> omega
  let A : Finset ℕ := {0,2*n,5*n}
  have hm (i : Fin 3) : h i∈A := by fin_cases i <;> simp [h,A]
  have bound : ∀j∈A,j ≤ 5*n := by
    intro j hmem
    simp [A] at hmem
    omega
  obtain ⟨c,c2,c3,c5,seeds⟩ := small_seed n
  have sm (j:ℕ) (hj:j∈A) : ¬8∣c+j ∧ ¬9∣c+j ∧ ¬25∣c+j := by
    simp [A] at hj
    rcases hj with rfl|rfl|rfl
    · simpa using seeds 0 (by simp)
    · exact seeds 2 (by simp)
    · exact seeds 5 (by simp)
  obtain ⟨D,R,E,dpos,d1800,rc,ends,blocked⟩ := weighted_certificate (5*n) c k hk A bound sm
  let U (i:Fin 3) := D / E (h i)
  let V (i:Fin 3) := (R+h i) / E (h i)
  have eu (i) : E (h i)*U i=D := Nat.mul_div_cancel' (ends _ (hm i)).2.1
  have ev (i) : E (h i)*V i=R+h i := Nat.mul_div_cancel' (ends _ (hm i)).2.2.1
  have lin (i t) : E (h i)*(U i*t+V i)=D*t+R+h i := by
    rw [Nat.mul_add,←Nat.mul_assoc,eu,ev,Nat.add_assoc]
  have up (i) : 0<U i := by
    by_contra! hz
    have := eu i
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at this
    omega
  have vp (i) : 0<V i := by
    have H := (ends _ (hm i)).2.2.2 2 Nat.prime_two ((by decide : 2∣1800).trans d1800)
    change ¬2∣V i at H
    exact Nat.pos_of_ne_zero (fun hz => H (hz ▸ dvd_zero _))
  have det (i j) (ne : i≠j) : U i*V j≠U j*V i := by
    intro bad
    have hprod : D*(R+h j)=D*(R+h i) := calc
      D*(R+h j) = (E (h i)*E (h j))*(U i*V j) := by
        rw [←eu i,←ev j];ring
      _ = (E (h i)*E (h j))*(U j*V i) := by rw [bad]
      _ = D*(R+h i) := by rw [←eu j,←ev i];ring
    exact ne (hi (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left dpos hprod)).symm)
  have adm (p : ℕ) (hp : p.Prime) : ∃ t, ∀i, ¬p∣U i*t+V i := by
    by_cases hpd : p∣D
    · exact ⟨0,fun i => by simpa [V] using (ends _ (hm i)).2.2.2 p hp hpd⟩
    · have hp4 : 3<p := by
        have hno : ¬p∣1800 := fun h => hpd (h.trans d1800)
        have hh := hp.two_le
        by_contra! hle
        interval_cases p <;> norm_num at hno
      obtain ⟨r,hr⟩ := avoid_three p hp4 h
      obtain ⟨t,htt⟩ := shift_surjective hp hpd R r
      refine ⟨t,fun i hd => hr i ?_⟩
      apply ((htt.add_right (h i)).dvd_iff (dvd_refl _)).mp
      rw [←lin i t]
      exact (dvd_mul_of_dvd_right hd _)
  intro M
  obtain ⟨t,ht,i,j,hij,fi,fj⟩ := gg U V up vp det adm (5*M+1)
  have wt (l : Fin 3) (fk : (U l*t+V l).primeFactorsList.length=2) :
      omegaCount (D*t+R+h l)=k+1 := by
    have ep := Nat.pos_of_dvd_of_pos (ends _ (hm l)).2.1 dpos
    have fp := vp l
    rw [←lin,count_mul ep (by omega), (ends _ (hm l)).1]
    change k-1+(U l*t+V l).primeFactorsList.length=k+1
    omega
  have dsmall : D*t+R ≡ c [MOD 1800] := by
    have ze : D*t ≡ 0 [MOD 1800] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left d1800 t)
    simpa using ze.add rc
  have pos : 5*M+1 ≤ D*t+R := by nlinarith
  obtain ⟨m,hm',hg⟩ := protected_triangle (D*t+R) n k (by omega) hn
    ((dsmall.dvd_iff (by decide : 2∣1800)).mpr c2)
    (((dsmall.add_right (2*n)).dvd_iff (by decide : 3∣1800)).mpr c3)
    ((dsmall.dvd_iff (by decide : 5∣1800)).mpr c5)
    (two_sites _ _ _ hij (wt i fi) (wt j fj)) (by
      intro y lo high ne
      let z := y-(D*t+R)
      have yz : y=D*t+R+z := by dsimp [z];omega
      have zmem : z∉A := by simp [A];omega
      obtain ⟨q,hq,qd,qr⟩ := blocked z (by omega) zmem
      have qy : q^(k+2)∣y := by
        rw [yz,Nat.add_assoc]
        exact dvd_add (dvd_mul_of_dvd_left qd _) qr
      have hcount := count_dvd (by omega : 0<y) qy
      rw [count_prime_pow hq] at hcount
      omega)
  exact ⟨m,by omega,hg⟩

#print axioms every_gap_recurs
end OMA.AlmostPrimeGap
