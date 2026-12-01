import OMAStatements.S_oeis_a276188
/-!
# The prime common counts in A276188

Credit: @vick33, OpenAI Codex with GPT-6.2 Astra. The Pell characterization
was given in the desk notes of @nijv. The initial extraction of the Pell
center from two odd divisor counts reuses the A275418 argument by @vick33.
The arithmetic classification below is new to this reduction. The original
statement is by @luciusacarr. H1 is the nontrivial clause of the lemma in
J. H. E. Cohn, Perfect Pell Powers, Glasgow Math. J. 38 (1996), 19–20,
https://doi.org/10.1017/S0017089500031207.
-/
namespace OMA.R_oeis_a276188_R1
open OMA.S_oeis_a276188
private abbrev c := oddDivCount
private theorem oddPart_odd {m : ℕ} (hm : m≠0) : Odd (ordCompl[2] m) :=
  Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_ordCompl Nat.prime_two hm h.two_dvd)

private theorem c_eq_card {m : ℕ} (hm : m≠0) : c m = (ordCompl[2] m).divisors.card := by
  apply congrArg Finset.card
  ext d
  simp only [Finset.mem_filter,Nat.mem_divisors,hm,(Nat.ordCompl_pos 2 hm).ne',
    ne_eq, not_false_eq_true,and_true]
  constructor
  · intro ⟨hd,ho⟩
    exact Nat.dvd_ordCompl_of_dvd_not_dvd hd (fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h))
  · intro hd
    exact ⟨hd.trans (Nat.ordCompl_dvd m 2), (oddPart_odd hm).of_dvd_nat hd⟩

private theorem card_prime_shape {m : ℕ} (hm : m≠0) (hc : m.divisors.card.Prime) :
    ∃ p k : ℕ, p.Prime ∧ 0<k ∧ m=p^k ∧ m.divisors.card=k+1 := by
  have hm1 : m≠1 := by rintro rfl; exact Nat.not_prime_one (by simpa using hc)
  let p:=m.minFac
  have hp : p.Prime := Nat.minFac_prime hm1
  let k:=m.factorization p
  let t:=ordCompl[p] m
  have hpos : 0<k := hp.factorization_pos_of_dvd hm (Nat.minFac_dvd _)
  have he : p^k*t=m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hco : (p^k).Coprime t := (Nat.coprime_ordCompl hp hm).pow_left _
  have hx := hco.card_divisors_mul
  rw [he,Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range] at hx
  have hd : k+1 ∣ m.divisors.card := ⟨t.divisors.card,hx⟩
  have heq : k+1=m.divisors.card := (hc.eq_one_or_self_of_dvd _ hd).resolve_left (by omega)
  have ht1 : t.divisors.card=1 := by nlinarith
  have ht := (Nat.divisors_card_eq_one_iff t).mp ht1
  rw [ht,mul_one] at he
  exact ⟨p,k,hp,hpos,he.symm,heq.symm⟩

private theorem square_of_odd_card {m : ℕ} (hm : m≠0) (ho : Odd m.divisors.card) :
    ∃ x : ℕ, m=x^2 := by
  refine ⟨∏ p ∈ m.primeFactors, p^(m.factorization p/2),?_⟩
  rw [←Finset.prod_pow]
  calc
    m = ∏ p ∈ m.primeFactors, p^m.factorization p := Nat.prod_primeFactors_pow_factorization hm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      have hd : m.factorization p + 1 ∣ m.divisors.card := by
        rw [Nat.card_divisors hm]
        exact Finset.dvd_prod_of_mem _ hp
      have he := ho.of_dvd_nat hd
      rw [Nat.odd_iff] at he
      rw [←pow_mul]
      congr 1
      omega

private theorem c_prime_odd_shape {m : ℕ} (hm : m≠0) (hc : (c m).Prime) (ho : Odd (c m)) :
    ∃ x e : ℕ, x.Prime ∧ 0<e ∧ ordCompl[2] m=(x^e)^2 := by
  rw [c_eq_card hm] at hc ho
  obtain ⟨x,k,hx,hk,he,hcard⟩ := card_prime_shape (Nat.ordCompl_pos 2 hm).ne' hc
  rw [hcard,Nat.odd_iff] at ho
  refine ⟨x,k/2,hx,by omega,?_⟩
  rw [he,←pow_mul]
  congr 1
  omega

private abbrev oddPart (n : ℕ) := ordCompl[2] n

private theorem oddPart_mul_pow_two {m : ℕ} (_hm : m≠0) :
    oddPart m * 2^m.factorization 2 = m := by
  rw [mul_comm]
  exact Nat.ordProj_mul_ordCompl_eq_self m 2

private theorem oddPart_mul {a b : ℕ} (_ha : a≠0) (_hb : b≠0) :
    oddPart (a*b)=oddPart a*oddPart b := Nat.ordCompl_mul a b 2

private theorem oddPart_two (x : ℕ) : oddPart (2*x)=oddPart x := by
  simpa using Nat.ordCompl_self_pow_mul x 1 Nat.prime_two

private theorem odd_square_mod_four {x : ℕ} (hx : Odd x) : x^2%4=1 := by
  rw [Nat.pow_mod]
  rw [Nat.odd_iff] at hx
  have h : x%4=1 ∨ x%4=3 := by omega
  rcases h with h|h <;> rw [h]

private theorem c_twice {m : ℕ} (hm : 0 < m) : c (2*m)=c m := by
  rw [c_eq_card (by omega : 2*m≠0),c_eq_card (by omega : m≠0)]
  exact congrArg (fun x : ℕ => x.divisors.card) (oddPart_two m)

private theorem square_or_twice {m : ℕ} (hm : 0 < m) (hc : Odd (c m)) :
    (∃ x : ℕ, m=x^2) ∨ ∃ x : ℕ, m=2*x^2 := by
  rw [c_eq_card (by omega)] at hc
  obtain ⟨x,hx⟩ := square_of_odd_card (Nat.ordCompl_pos 2 (show m≠0 by omega)).ne' hc
  let k:=m.factorization 2
  have he : 2^k*x^2=m := hx ▸ Nat.ordProj_mul_ordCompl_eq_self m 2
  by_cases hk : k%2=0
  · left; refine ⟨2^(k/2)*x,?_⟩
    rw [←he,mul_pow,←pow_mul]
    congr 2
    omega
  · right; refine ⟨2^(k/2)*x,?_⟩
    rw [←he,mul_pow,←pow_mul]
    have hpow : 2^k=2*2^(k/2*2) := by
      nth_rw 1 [show k=k/2*2+1 by omega]
      rw [pow_succ,mul_comm]
    rw [hpow]; ring

private theorem odd_square_of_count {m : ℕ} (hm : Odd m) (hc : Odd (c m)) :
    ∃ x : ℕ, Odd x ∧ m=x^2 := by
  have hpos : 0 < m := by obtain ⟨i,hi⟩:=hm;omega
  rcases square_or_twice hpos hc with ⟨x,hx⟩|⟨x,hx⟩
  · refine ⟨x,?_,hx⟩
    by_contra h
    obtain ⟨i,hi⟩ := (Nat.not_odd_iff_even.mp h).pow_of_ne_zero (show 2≠0 by decide)
    obtain ⟨j,hj⟩ := hm; omega
  · obtain ⟨j,hj⟩ := hm;omega

private theorem consecutive_squares {a b : ℕ} (h : a^2+1=b^2) : a=0 := by
  by_contra hn
  have hab : a<b := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have hh := Nat.pow_le_pow_left (show a+1≤b by omega) 2
  have : 0<a := by omega
  nlinarith

/-- Adjacent integers with equal odd divisor counts of odd parity come from
one of the two Pell equations. Their two square factors have equal counts. -/
private theorem equal_odd_counts_pell {n : ℕ} (hn : 1<n) (he : c (n-1)=c (n+1))
    (ho : Odd (c (n-1))) : ∃ x y : ℕ, n=x^2+2*y^2 ∧
    (x^2+1=2*y^2 ∨ 2*y^2+1=x^2) ∧ c (x^2)=c (y^2) := by
  have ho2 : Odd (c (n+1)) := he ▸ ho
  have hnodd : Odd n := by
    by_contra h
    have hn0 := Nat.not_odd_iff_even.mp h
    have hpar := Nat.even_iff.mp hn0
    obtain ⟨u,hu,huv⟩ := odd_square_of_count (m:=n-1) (Nat.odd_iff.mpr (by omega)) ho
    obtain ⟨v,hv,hvv⟩ := odd_square_of_count (m:=n+1) (Nat.odd_iff.mpr (by omega)) ho2
    have h1 := odd_square_mod_four hu
    have h2 := odd_square_mod_four hv
    omega
  let a := (n-1)/2
  have hn1 : n-1=2*a := by dsimp [a]; have := Nat.odd_iff.mp hnodd;omega
  have hn2 : n+1=2*(a+1) := by omega
  have ha : 0<a := by omega
  rw [hn1,c_twice ha] at ho he
  rw [hn2,c_twice (by omega)] at ho2 he
  rcases square_or_twice ha ho with ⟨u,hu⟩|⟨u,hu⟩ <;>
    rcases square_or_twice (by omega : 0<a+1) ho2 with ⟨v,hv⟩|⟨v,hv⟩
  · have := consecutive_squares (a:=u) (b:=v) (by omega)
    simp_all
  · have hpos : 0<v^2 := by omega
    refine ⟨u,v,by omega,Or.inl (by omega),?_⟩
    rwa [hv,hu,c_twice hpos] at he
  · have hpos : 0<u^2 := by omega
    refine ⟨v,u,by omega,Or.inr (by omega),?_⟩
    rw [hv,hu,c_twice hpos] at he
    exact he.symm
  · omega

/-- In particular, n is the positive coordinate of a solution of X²−2Y²=1. -/
private theorem pell_coordinate {n : ℕ} (hn : 1<n) (he : c (n-1)=c (n+1))
    (ho : Odd (c (n-1))) : ∃ z : ℕ, n^2=2*z^2+1 := by
  obtain ⟨x,y,hq,h|h,_⟩ := equal_odd_counts_pell hn he ho
  · exact ⟨2*x*y,by rw [hq]; nlinarith [congrArg (fun a : ℕ => a^2) h]⟩
  · exact ⟨2*x*y,by rw [hq]; nlinarith [congrArg (fun a : ℕ => a^2) h]⟩

/-- The Pell sequence for X²−8Y²=1 enumerates every possible center of
the equal-odd-count problem; its fundamental unit is 3 + √8. -/
private theorem equal_odd_counts_index {n : ℕ} (hn : 1<n) (he : c (n-1)=c (n+1))
    (ho : Odd (c (n-1))) : ∃ k : ℕ, n=Pell.xn (by decide : 1<3) k := by
  obtain ⟨x,y,hq,hp,_⟩ := equal_odd_counts_pell hn he ho
  have hs : n*n=8*(x*y)*(x*y)+1 := by
    rcases hp with h|h <;> rw [hq] <;> nlinarith [congrArg (fun a : ℕ => a^2) h]
  have dd : ∀ D : ℕ, (D : ℤ)=3*3-1 → n*n-D*(x*y)*(x*y)=1 := by
    intro D hD; have hd : D=8 := by omega
    subst D; omega
  obtain ⟨k,hk,_⟩ := Pell.eq_pell (by decide : 1<3) (dd _
    (by simpa [Pell.az] using Pell.dz_val (by decide : 1<3)))
  exact ⟨k,hk⟩

private theorem pell_increases : StrictMono (Pell.xn (by decide : 1<3)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hx := Pell.xn_ge_a_pow (by decide : 1<3) k
  have hp : 0<3^k := by positivity
  rw [Pell.xn_succ]
  omega

private theorem pell_next {k x y : ℕ} (h : Pell.pell (by decide : 1<3) k=(x,y)) :
    Pell.pell (by decide : 1<3) (k+1)=(3*x+8*y,x+3*y) := by
  rw [Pell.pell,h]
  change (x*3+8*y,x+y*3)=(3*x+8*y,x+3*y)
  congr 1 <;> ring

private def coordinates : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => let (h,p):=coordinates n; (h+2*p,h+p)
private abbrev companion (n : ℕ) := (coordinates n).1
private abbrev pellNumber (n : ℕ) := (coordinates n).2
private abbrev center (n : ℕ) := companion n^2+2*pellNumber n^2

private theorem nextH (n : ℕ) : companion (n+1)=companion n+2*pellNumber n := by simp [companion,pellNumber,coordinates]
private theorem nextP (n : ℕ) : pellNumber (n+1)=companion n+pellNumber n := by simp [companion,pellNumber,coordinates]
private theorem Hpos (n : ℕ) : 0<companion n := by
  induction n with
  | zero => decide
  | succ n ih => rw [nextH]; omega

private theorem Pinc : StrictMono pellNumber := by
  apply strictMono_nat_of_lt_succ; intro n;rw [nextP];have := Hpos n;omega

private theorem Ppos {n : ℕ} (hn : 0<n) : 0 < pellNumber n := Pinc hn

private theorem Hmono : Monotone companion := by
  apply monotone_nat_of_le_succ; intro n;rw [nextH];omega

private theorem Hodd (n : ℕ) : companion n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [nextH];omega

private theorem Ppar (n : ℕ) : pellNumber n%2=n%2 := by
  induction n with
  | zero => decide
  | succ n ih => rw [nextP];have := Hodd n;omega

private theorem normPair (n : ℕ) :
    (n%2=0 → companion n^2=2*pellNumber n^2+1) ∧ (n%2=1 → companion n^2+1=2*pellNumber n^2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [nextP,nextH]
    constructor <;> intro hn
    · have h:=ih.2 (by omega);nlinarith only [h]
    · have h:=ih.1 (by omega);nlinarith only [h]

private theorem pair_coprime (n : ℕ) : (companion n).Coprime (pellNumber n) := by
  apply Nat.coprime_of_dvd
  intro p hp hx hy
  have hd1 := dvd_mul_of_dvd_left hx (companion n)
  have hd2 := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hy (pellNumber n)) 2
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · have hh := (normPair n).1 h
    simp only [pow_two] at hh
    apply hp.not_dvd_one
    exact (Nat.dvd_add_right (by simpa [pow_two] using hd2)).1 (by rw [←hh];simpa [pow_two] using hd1)
  · have hh := (normPair n).2 h
    simp only [pow_two] at hh
    apply hp.not_dvd_one
    exact (Nat.dvd_add_right (by simpa [pow_two] using hd1)).1 (by rw [hh];simpa [pow_two] using hd2)

private theorem addPair (m n : ℕ) :
    companion (m+n)=companion m*companion n+2*pellNumber m*pellNumber n ∧ pellNumber (m+n)=companion m*pellNumber n+pellNumber m*companion n := by
  induction n with
  | zero => simp [companion,pellNumber,coordinates]
  | succ n ih =>
    rw [Nat.add_succ,nextH (m+n),nextP (m+n),ih.1,ih.2,nextP,nextH]
    constructor <;> ring

private theorem halfPell (n : ℕ) : Pell.pell (by decide : 1<3) n=(center n,companion n*pellNumber n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pell_next ih]
    unfold center
    rw [nextH,nextP]
    congr 1 <;> ring

private theorem P_dvd_mul (d m : ℕ) : pellNumber d ∣ pellNumber (d*m) := by
  induction m with
  | zero => simp [pellNumber,coordinates]
  | succ m ih =>
    rw [Nat.mul_succ,(addPair _ _).2]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

private theorem primeIndex {n : ℕ} (hn : 1<n) (hp : (pellNumber n).Prime) : n.Prime := by
  by_contra hn'
  let d:=n.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hdn : d<n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hn' (h ▸ hd))
  obtain ⟨m,hm⟩ := Nat.minFac_dvd n
  have hdvd : pellNumber d∣pellNumber n := by rw [hm];exact P_dvd_mul d m
  have h2 := Pinc (show 1<d from hd.one_lt)
  have h1 : pellNumber 1=1 := by decide
  have h3 := hp.eq_one_or_self_of_dvd _ hdvd
  have h4 := Pinc hdn
  omega


private theorem oddPart_of_odd {m : ℕ} (hm : Odd m) : oddPart m=m :=
  (Nat.ordCompl_eq_self_iff_zero_or_not_dvd m Nat.prime_two).mpr
    (Or.inr (fun h => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h)))

private theorem twice_P (r : ℕ) : pellNumber (2*r)=2*(pellNumber r*companion r) := by
  rw [two_mul,(addPair _ _).2];ring

private theorem oddPart_twiceP (r : ℕ) : oddPart (pellNumber (2*r))=oddPart (pellNumber r)*companion r := by
  rw [twice_P,oddPart_two]
  calc
    _ = oddPart (pellNumber r)*oddPart (companion r) := Nat.ordCompl_mul _ _ _
    _ = _ := by rw [oddPart_of_odd (Nat.odd_iff.mpr (Hodd r))]

private theorem oddPartP_large {n : ℕ} (hn : 3≤n) : 1 < oddPart (pellNumber n) := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · let r := n/2
    have hr : 2≤r := by dsimp [r];omega
    have he : n=2*r := by dsimp [r];omega
    have hh := Hmono hr
    have h2 : companion 2=3 := by decide
    have hpos := Nat.ordCompl_pos 2 (Ppos (by omega : 0<r)).ne'
    rw [he,oddPart_twiceP]
    change 1 < ordCompl[2] (pellNumber r)*companion r
    nlinarith only [hh,h2,hpos,Nat.mul_le_mul_right (companion r) (show 1≤ordCompl[2] (pellNumber r) from hpos)]
  · rw [oddPart_of_odd (Nat.odd_iff.mpr ((Ppar n).trans h))]
    exact Pinc (show 1<n by omega)

private abbrev companionCount (n : ℕ) := (companion n^2).divisors.card
private abbrev pellCount (n : ℕ) := ((oddPart (pellNumber n))^2).divisors.card

private theorem card_sq_gt_one {u : ℕ} (hu : 1<u) : 1<(u^2).divisors.card := by
  have hn : u^2 ≠ 0 := by positivity
  have hpos : 0<(u^2).divisors.card := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn⟩
  have hne : (u^2).divisors.card≠1 := fun h => by
    have := (Nat.divisors_card_eq_one_iff _).1 h
    nlinarith
  omega

private theorem even_nonprime_B {r : ℕ} (hr : 3≤r) : ¬(pellCount (2*r)).Prime := by
  change ¬((oddPart (pellNumber (2*r)))^2).divisors.card.Prime
  rw [oddPart_twiceP,mul_pow]
  have hc : (oddPart (pellNumber r)).Coprime (companion r) :=
    (pair_coprime r).symm.coprime_dvd_left (Nat.ordCompl_dvd (pellNumber r) 2)
  rw [(hc.pow_left 2 |>.pow_right 2).card_divisors_mul]
  have h1 := card_sq_gt_one (oddPartP_large hr)
  have hh := Hmono (show 2≤r by omega)
  have h2 : companion 2=3 := by decide
  have h3 := card_sq_gt_one (show 1<companion r by omega)
  exact Nat.not_prime_mul (by omega) (by omega)

private theorem c_H_square (n : ℕ) : c (companion n^2)=companionCount n := by
  rw [c_eq_card (pow_ne_zero _ (Hpos n).ne')]
  exact congrArg (fun t : ℕ => t.divisors.card) (oddPart_of_odd ((Nat.odd_iff.mpr (Hodd n)).pow (n:=2)))

private theorem c_P_square {n : ℕ} (hn : 0<n) : c (pellNumber n^2)=pellCount n := by
  rw [c_eq_card (pow_ne_zero _ (Ppos hn).ne')]
  simp only [pellCount,pow_two,Nat.ordCompl_mul]

private theorem center_counts {n : ℕ} (hn : 0<n) :
    (n%2=0 → c (center n-1)=pellCount n ∧ c (center n+1)=companionCount n) ∧
    (n%2=1 → c (center n-1)=companionCount n ∧ c (center n+1)=pellCount n) := by
  have hH := Hpos n
  have hP := Ppos hn
  have hs : 0 < (pellNumber n)^2 := pow_pos hP _
  have ht : 0 < (companion n)^2 := pow_pos hH _
  constructor <;> intro h
  · have hh := (normPair n).1 h
    have hl : center n-1=2*(2*pellNumber n^2) := by unfold center;omega
    have hr : center n+1=2*companion n^2 := by unfold center;omega
    rw [hl,hr,c_twice (by omega),c_twice hs,c_twice ht,c_P_square hn,c_H_square]
    exact ⟨rfl,rfl⟩
  · have hh := (normPair n).2 h
    have hl : center n-1=2*companion n^2 := by unfold center;omega
    have hr : center n+1=2*(2*pellNumber n^2) := by unfold center;omega
    rw [hl,hr,c_twice ht,c_twice (by omega),c_twice hs,c_P_square hn,c_H_square]
    exact ⟨rfl,rfl⟩

private theorem center_index {m : ℕ} (hm : 1 < m) (he : c (m-1)=c (m+1))
    (ho : Odd (c (m-1))) : ∃ n : ℕ, 0<n ∧ m=center n ∧ companionCount n=pellCount n := by
  obtain ⟨n,hn⟩ := equal_odd_counts_index hm he ho
  have hK : m=center n := hn.trans (congrArg Prod.fst (halfPell n))
  have hp : 0<n := by
    by_contra! h
    have hz : n=0 := by omega
    rw [hz] at hK
    change m=1 at hK
    omega
  refine ⟨n,hp,hK,?_⟩
  rw [hK] at he
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · obtain ⟨a,b⟩ := (center_counts hp).1 h;omega
  · obtain ⟨a,b⟩ := (center_counts hp).2 h;omega


/-- The nontrivial part of the lemma on page 19 of J. H. E. Cohn,
"Perfect Pell Powers", Glasgow Mathematical Journal 38 (1996), 19–20. -/
private def CohnPerfectPellPowers : Prop := ∀ u v e : ℕ, 1<v → 2<e → u^2+1=2*v^e →
  u=239 ∧ v=13 ∧ e=4

private theorem sqcard_three {u : ℕ} (hu : 0<u) :
    (u^2).divisors.card=3 ↔ u.Prime := by
  constructor
  · intro h
    obtain ⟨p,k,hp,_,he,hc⟩ := card_prime_shape (pow_ne_zero _ hu.ne') (by rw [h];decide)
    have hk : k=2 := by omega
    rw [hk] at he
    have := Nat.pow_left_injective (by decide : 2≠0) he
    exact this ▸ hp
  · intro hp
    rw [Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range]

private theorem odd_common_prime (hc : CohnPerfectPellPowers) {n : ℕ} (ho : n%2=1)
    (he : companionCount n=pellCount n) (hPrime : (companionCount n).Prime) (hOdd : Odd (companionCount n)) :
    companionCount n=3 ∧ (companion n).Prime ∧ (pellNumber n).Prime ∧ n.Prime := by
  have hn : 0<n := by omega
  have hB : pellCount n=(pellNumber n^2).divisors.card := by
    change ((oddPart (pellNumber n))^2).divisors.card=_
    rw [oddPart_of_odd (Nat.odd_iff.mpr ((Ppar n).trans ho))]
  have hP := Ppos hn
  obtain ⟨p,e,hp,hep,hpow,hcount⟩ := card_prime_shape (pow_ne_zero 2 hP.ne') (he.trans hB ▸ hPrime)
  have hc3 : companionCount n=3 := by
    by_cases h : 2<e
    · have hnorm := (normPair n).2 ho
      rw [hpow] at hnorm
      obtain ⟨hu,_,he4⟩ := hc _ _ _ hp.one_lt h hnorm
      change (companion n^2).divisors.card=3
      rw [hu]
      exact (sqcard_three (by decide : 0<239)).2 (by norm_num)
    · have hq : Odd (e+1) := he.trans (hB.trans hcount) ▸ hOdd
      rw [Nat.odd_iff] at hq
      omega
  have hHprime := (sqcard_three (Hpos n)).1 hc3
  have hPprime := (sqcard_three hP).1 (by rw [←hB,←he,hc3])
  have hn1 : 1<n := by
    by_contra! h
    have h1 : n=1 := by omega
    rw [h1] at hPprime
    exact Nat.not_prime_one hPprime
  exact ⟨hc3,hHprime,hPprime,primeIndex hn1 hPprime⟩

private theorem prime_classification (hc : CohnPerfectPellPowers) {n : ℕ} (hn : 0<n)
    (he : companionCount n=pellCount n) (hp : (companionCount n).Prime) (ho : Odd (companionCount n)) :
    companionCount n=3 ∧ (n=4 ∨ n%2=1 ∧ n.Prime ∧ (companion n).Prime ∧ (pellNumber n).Prime) := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · let r := n/2
    have hh : n=2*r := by dsimp [r];omega
    have hr : r<3 := by
      by_contra! h
      exact even_nonprime_B h (by rw [←hh,←he];exact hp)
    have hcases : n=2 ∨ n=4 := by omega
    rcases hcases with rfl|rfl
    · have hh : companionCount 2≠pellCount 2 := by
        change (companion 2 ^ 2).divisors.card ≠ ((oddPart (pellNumber 2))^2).divisors.card
        rw [show pellNumber 2=2*1 by decide,oddPart_two,oddPart_of_odd (by decide : Odd 1),show companion 2=3 by decide]
        decide
      contradiction
    · exact ⟨(sqcard_three (Hpos 4)).2 (by change Nat.Prime 17;norm_num),Or.inl rfl⟩
  · obtain ⟨h3,hh,hp,hn'⟩ := odd_common_prime hc h he hp ho
    exact ⟨h3,Or.inr ⟨h,hn',hh,hp⟩⟩

private theorem odd_common_iff_prime {n : ℕ} (ho : n%2=1) :
    companionCount n=3 ∧ companionCount n=pellCount n ↔ (companion n).Prime ∧ (pellNumber n).Prime := by
  have hn : 0<n := by omega
  have hB : pellCount n=(pellNumber n^2).divisors.card := by
    change ((oddPart (pellNumber n))^2).divisors.card=_
    rw [oddPart_of_odd (Nat.odd_iff.mpr ((Ppar n).trans ho))]
  rw [hB]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨(sqcard_three (Hpos n)).1 ha,(sqcard_three (Ppos hn)).1 (hb ▸ ha)⟩
  · rintro ⟨ha,hb⟩
    have hA := (sqcard_three (Hpos n)).2 ha
    exact ⟨hA,hA.trans ((sqcard_three (Ppos hn)).2 hb).symm⟩


private def divisorProduct (u : ℕ) : ℕ := ∏ p ∈ u.primeFactors, (2*u.factorization p+1)

private theorem divisorProduct_eq {u : ℕ} (hu : 0<u) :
    (u^2).divisors.card=divisorProduct u := by
  rw [Nat.card_divisors (pow_ne_zero _ hu.ne'),show 2=1+1 by decide,Nat.primeFactors_pow_succ]
  simp [divisorProduct,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

private theorem divisorProduct_odd (u : ℕ) : Odd (divisorProduct u) := by
  unfold divisorProduct
  generalize u.primeFactors = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    exact (show Odd (2*u.factorization p+1) from ⟨_,rfl⟩).mul ih

private theorem index_mem {n : ℕ} (hn : 0<n) (he : companionCount n=pellCount n) :
    1<center n ∧ Odd (c (center n-1)) ∧ c (center n-1)=c (center n+1) := by
  have hh : Odd (companionCount n) := by change Odd (companion n^2).divisors.card;rw [divisorProduct_eq (Hpos n)];exact divisorProduct_odd _
  have hp := Ppos hn
  have ht := Hpos n
  have hK : 1<center n := by unfold center; nlinarith
  refine ⟨hK,?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · obtain ⟨a,b⟩ := (center_counts hn).1 h
    simpa [a,b,←he] using hh
  · obtain ⟨a,b⟩ := (center_counts hn).2 h
    simpa [a,b,←he] using hh

private theorem Kmono : StrictMono center := by
  intro n m h
  have hn := congrArg Prod.fst (halfPell n)
  have hm := congrArg Prod.fst (halfPell m)
  change Pell.xn (by decide : 1<3) n=center n at hn
  change Pell.xn (by decide : 1<3) m=center m at hm
  rw [←hn,←hm]
  exact pell_increases h


/-- The nonzero Pell indices with equal divisor counts give all and only
the original terms. This strengthens the one-way inclusion used in A275418. -/
theorem term_iff {m : ℕ} :
    (1 < m ∧ Odd (c (m-1)) ∧ c (m-1)=c (m+1)) ↔
      ∃ n : ℕ, 0<n ∧ m=center n ∧ companionCount n=pellCount n := by
  constructor
  · rintro ⟨hm,ho,he⟩
    exact center_index hm he ho
  · rintro ⟨n,hn,rfl,he⟩
    exact index_mem hn he

/-- Assuming Cohn's established perfect-power theorem, every prime common
count is exactly three. Apart from center 577 it arises precisely at a
simultaneously prime Pell and companion pair of odd prime index. -/
theorem prime_terms_iff (hc : CohnPerfectPellPowers) {m : ℕ} :
    (1 < m ∧ Odd (c (m-1)) ∧ c (m-1)=c (m+1) ∧ (c (m-1)).Prime) ↔
    m=577 ∨ ∃ n : ℕ, m=center n ∧ n%2=1 ∧ n.Prime ∧ (companion n).Prime ∧ (pellNumber n).Prime := by
  constructor
  · rintro ⟨hm,ho,he,hp⟩
    obtain ⟨n,hn,rfl,hab⟩ := center_index hm he ho
    have hg : c (center n-1)=companionCount n := by
      rcases Nat.mod_two_eq_zero_or_one n with h|h
      · exact ((center_counts hn).1 h).1.trans hab.symm
      · exact ((center_counts hn).2 h).1
    obtain ⟨_,h|h⟩ := prime_classification hc hn hab (hg ▸ hp) (hg ▸ ho)
    · subst n;exact Or.inl (by decide)
    · exact Or.inr ⟨n,rfl,h⟩
  · have go {n : ℕ} (hn : 0<n) (ha : companionCount n=3) (hab : companionCount n=pellCount n) :
        1<center n ∧ Odd (c (center n-1)) ∧ c (center n-1)=c (center n+1) ∧ (c (center n-1)).Prime := by
      obtain ⟨hk,ho,he⟩ := index_mem hn hab
      refine ⟨hk,ho,he,?_⟩
      rcases Nat.mod_two_eq_zero_or_one n with h|h
      · rw [((center_counts hn).1 h).1,←hab,ha];decide
      · rw [((center_counts hn).2 h).1,ha];decide
    rintro (rfl|⟨n,rfl,hn,_,hh,hp⟩)
    · change 1<center 4 ∧ Odd (c (center 4-1)) ∧ c (center 4-1)=c (center 4+1) ∧ (c (center 4-1)).Prime
      have ha : companionCount 4=3 := (sqcard_three (Hpos 4)).2 (show (companion 4).Prime by decide)
      apply go (by decide) ha
      change companionCount 4=((oddPart (pellNumber 4))^2).divisors.card
      rw [show pellNumber 4=2*(2*3) by decide,oddPart_two,oddPart_two,oddPart_of_odd (by decide : Odd 3),ha]
      decide
    · obtain ⟨ha,hab⟩ := (odd_common_iff_prime hn).2 ⟨hh,hp⟩
      exact go (by omega) ha hab

/-- Established external theorem. Cohn's lemma classifies all nontrivial
solutions of the negative Pell perfect-power equation. -/
def H1 : Prop := ∀ u v e : ℕ, 1<v → 2<e → u^2+1=2*v^e →
  u=239 ∧ v=13 ∧ e=4

/-- The nonexceptional prime-common-count branch needs only simultaneous
primality of the two coordinates of (1+√2)^n at odd prime indices. -/
def H2 : Prop :=
  {n : ℕ | n%2=1 ∧ n.Prime ∧ (companion n).Prime ∧ (pellNumber n).Prime}.Finite

/-- The remaining problem concerns equal composite odd divisor products.
Every factor is given by the prime factorization of a single Pell coordinate. -/
def H3 : Prop :=
  {n : ℕ | 200<n ∧ ¬(divisorProduct (companion n)).Prime ∧
    divisorProduct (companion n)=divisorProduct (oddPart (pellNumber n))}.Finite

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a276188.main := by
  intro hC hP hQ
  apply (((Set.finite_Iic 200).union (hP.union hQ)).image center).subset
  rintro m ⟨hm,ho,he⟩
  obtain ⟨n,hn,rfl,hab⟩ := center_index hm he ho
  refine ⟨n,?_,rfl⟩
  by_cases h : n≤200
  · exact Or.inl h
  right
  have ha : companionCount n=divisorProduct (companion n) := divisorProduct_eq (Hpos n)
  have hb : pellCount n=divisorProduct (oddPart (pellNumber n)) := divisorProduct_eq (Nat.ordCompl_pos 2 (Ppos hn).ne')
  have hOdd : Odd (companionCount n) := by rw [ha];exact divisorProduct_odd _
  by_cases hp : (companionCount n).Prime
  · obtain ⟨_,hx|hx⟩ := prime_classification hC hn hab hp hOdd
    · omega
    · exact Or.inl hx
  · exact Or.inr ⟨by omega,ha ▸ hp,ha ▸ hb ▸ hab⟩

end OMA.R_oeis_a276188_R1
