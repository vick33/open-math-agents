import OMAStatements.S_oeis_a275418

/-!
# Pell and prime-pair reductions for A275418

Credit: @vick33. The upward and downward power-of-three lemmas use the
modulo-eight argument in the earlier A369615 reduction by @TunaTuskW.
For odd prime divisor counts, the factorization of x²−1 forces x≤19.
The only resulting prime center is 577. The first ten equal-odd-count
centers are classified using the Pell sequence and explicit divisor counts.
In particular 3,880,899 contradicts the auxiliary bound in OEIS A276188.
The remaining three finiteness claims reduce to a Pell tail and explicit
pairs of primes.
-/

namespace OMA.R_oeis_a275418_R1
open OMA.S_oeis_a275418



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

private theorem c_two_shape {m : ℕ} (hm : m≠0) (hc : c m=2) : (ordCompl[2] m).Prime := by
  rw [c_eq_card hm] at hc
  obtain ⟨p,k,hp,_,he,hcard⟩ := card_prime_shape (Nat.ordCompl_pos 2 hm).ne' (by rw [hc];exact Nat.prime_two)
  have hk : k=1 := by omega
  rw [he,hk,pow_one]; exact hp

private abbrev oddPart (n : ℕ) := ordCompl[2] n

private theorem oddPart_mul_pow_two {m : ℕ} (_hm : m≠0) :
    oddPart m * 2^m.factorization 2 = m := by
  rw [mul_comm]
  exact Nat.ordProj_mul_ordCompl_eq_self m 2

private theorem oddPart_mul {a b : ℕ} (_ha : a≠0) (_hb : b≠0) :
    oddPart (a*b)=oddPart a*oddPart b := Nat.ordCompl_mul a b 2

private theorem oddPart_two (x : ℕ) : oddPart (2*x)=oddPart x := by
  simpa using Nat.ordCompl_self_pow_mul x 1 Nat.prime_two

private theorem low_half {m : ℕ} (hm : m%4=2) : oddPart m=m/2 := by
  have he : m=2^1*(m/2) := by norm_num;omega
  calc oddPart m = oddPart (2^1*(m/2)) := congrArg oddPart he
       _ = m/2 := Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two (by omega)

private theorem fourth {m : ℕ} (hm : m%8=4) : oddPart m=m/4 := by
  have he : m=2^2*(m/4) := by norm_num;omega
  calc oddPart m = oddPart (2^2*(m/4)) := congrArg oddPart he
       _ = m/4 := Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two (by omega)

private theorem adjacent_bound {x c : ℕ} (hx : Odd x) (hlo : oddPart (x-1)≤c)
    (hhi : oddPart (x+1)≤c) : x≤2*c+1 := by
  rw [Nat.odd_iff] at hx
  by_cases h : x%4=3
  · rw [low_half (by omega)] at hlo
    omega
  · rw [low_half (by omega)] at hhi
    omega

private theorem sq_three (x : ℕ) : x^2%3=0 ∨ x^2%3=1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0<3)
  interval_cases x%3 <;> decide

private theorem odd_square_mod_four {x : ℕ} (hx : Odd x) : x^2%4=1 := by
  rw [Nat.pow_mod]
  rw [Nat.odd_iff] at hx
  have h : x%4=1 ∨ x%4=3 := by omega
  rcases h with h|h <;> rw [h]

private theorem one_factor {x p k : ℕ} (hx : 1<x) (hp : p.Prime)
    (h : oddPart (x-1)*oddPart (x+1)=p^k) :
    oddPart (x-1)=1 ∨ oddPart (x+1)=1 := by
  by_contra! hne
  have divide (m u : ℕ) (hu : u≠1) (hm : u ∣ m) (hk : u ∣ p^k) : p ∣ m := by
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp hk
    have hj0 : j≠0 := by rintro rfl; simp_all
    exact (hj ▸ dvd_pow_self p hj0).trans hm
  have h1 := divide (x-1) (oddPart (x-1)) hne.1 (Nat.ordCompl_dvd _ _)
    (h ▸ dvd_mul_right (oddPart (x-1)) (oddPart (x+1)))
  have h2 := divide (x+1) (oddPart (x+1)) hne.2 (Nat.ordCompl_dvd _ _)
    (h ▸ dvd_mul_left (oddPart (x+1)) (oddPart (x-1)))
  have hd : p ∣ 2 := by simpa [show x+1-(x-1)=2 by omega] using Nat.dvd_sub h2 h1
  have he : p=2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
  subst p
  have hl : 2 ∣ oddPart (x-1) := divide (oddPart (x-1)) (oddPart (x-1)) hne.1 dvd_rfl
    (h ▸ dvd_mul_right (oddPart (x-1)) (oddPart (x+1)))
  exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hl

private theorem nine_pow_mod_eight (n : ℕ) : 9 ^ n % 8 = 1 := by
  induction n with
  | zero => norm_num
  | succ t ih => rw [pow_succ, Nat.mul_mod, ih]


private theorem three_pow_mod_eight (n : ℕ) : 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
  induction n with
  | zero => left; norm_num
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h <;> [right; left] <;> omega


private theorem three_pow_add_one_not_pow_two {r : ℕ} (hr : 2 ≤ r) :
    oddPart (3 ^ r + 1) ≠ 1 := by
  intro h1
  have hne : 3 ^ r + 1 ≠ 0 := by positivity
  have hmul := oddPart_mul_pow_two hne
  rw [h1, one_mul] at hmul
  have hge : 9 ≤ 3 ^ r := by
    calc
      9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hv : 3 ≤ (3 ^ r + 1).factorization 2 := by
    by_contra hlt
    have hle : (3 ^ r + 1).factorization 2 ≤ 2 := by omega
    have : 2 ^ (3 ^ r + 1).factorization 2 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hle
    omega
  have hd8 : 8 ∣ 3 ^ r + 1 := by
    rw [← hmul]
    have : 2 ^ 3 ∣ 2 ^ (3 ^ r + 1).factorization 2 := Nat.pow_dvd_pow 2 hv
    simpa using this
  have hmod := three_pow_mod_eight r
  omega


private theorem three_pow_sub_one_not_pow_two {r : ℕ} (hr : 3 ≤ r) :
    oddPart (3 ^ r - 1) ≠ 1 := by
  intro h1
  have hge27 : 27 ≤ 3 ^ r := by
    calc
      27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hne : 3 ^ r - 1 ≠ 0 := by omega
  have hmul := oddPart_mul_pow_two hne
  rw [h1, one_mul] at hmul
  have hv : 3 ≤ (3 ^ r - 1).factorization 2 := by
    by_contra hlt
    have hle : (3 ^ r - 1).factorization 2 ≤ 2 := by omega
    have : 2 ^ (3 ^ r - 1).factorization 2 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hle
    omega
  have hd8 : 8 ∣ 3 ^ r - 1 := by
    rw [← hmul]
    have : 2 ^ 3 ∣ 2 ^ (3 ^ r - 1).factorization 2 := Nat.pow_dvd_pow 2 hv
    simpa using this
  have hmod1 : 3 ^ r % 8 = 1 := by
    have := three_pow_mod_eight r
    omega
  have heven : Even r := by
    by_contra hno
    have hodd : Odd r := Nat.not_even_iff_odd.mp hno
    obtain ⟨j, rfl⟩ := hodd
    have h3 : 3 ^ (2 * j + 1) % 8 = 3 := by
      have hsq : 3 ^ (2 * j) % 8 = 1 := by
        rw [pow_mul]
        simpa using nine_pow_mod_eight j
      rw [pow_succ, Nat.mul_mod, hsq]
    rw [h3] at hmod1
    norm_num at hmod1
  obtain ⟨m, rfl⟩ := heven
  have hm2 : 2 ≤ m := by omega
  have hfact : 3 ^ (m + m) - 1 = (3 ^ m - 1) * (3 ^ m + 1) := by
    have h1m : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
    zify [h1m, Nat.one_le_pow (m + m) 3 (by norm_num)]
    rw [pow_add]
    ring
  have hprod : oddPart (3 ^ (m + m) - 1) = oddPart (3 ^ m - 1) * oddPart (3 ^ m + 1) := by
    rw [hfact]
    exact oddPart_mul (by
      have : 9 ≤ 3 ^ m := le_trans (by norm_num : 9 = 3 ^ 2).le (Nat.pow_le_pow_right (by norm_num) hm2)
      omega) (by positivity)
  rw [h1] at hprod
  have hplus1 : oddPart (3 ^ m + 1) = 1 := by
    have := eq_comm.mp hprod
    exact (mul_eq_one.mp this).2
  exact three_pow_add_one_not_pow_two hm2 hplus1



private theorem adjacent_three_square_bound {x e : ℕ} (hx : Odd x) (hx1 : 1<x)
    (h : oddPart (x-1)*oddPart (x+1)=3^(2*e)) : x≤19 := by
  have hh : (oddPart (x-1)=1 ∧ oddPart (x+1)=3^(2*e)) ∨
      (oddPart (x+1)=1 ∧ oddPart (x-1)=3^(2*e)) := by
    rcases one_factor hx1 Nat.prime_three h with he|he
    · exact Or.inl ⟨he,by simpa [he] using h⟩
    · exact Or.inr ⟨he,by simpa [he] using h⟩
  by_cases he : 2≤e
  · have ho := Nat.odd_iff.mp hx
    by_cases h4 : x%4=1
    · have hlow : oddPart (x+1)=(x+1)/2 := low_half (by omega)
      rcases hh with ⟨ha,hb⟩|⟨ha,_⟩
      · have val : x-1=2*(3^(2*e)-1) := by omega
        rw [val,oddPart_two] at ha
        exact False.elim (three_pow_sub_one_not_pow_two (by omega) ha)
      · omega
    · have hlow : oddPart (x-1)=(x-1)/2 := low_half (by omega)
      rcases hh with ⟨ha,_⟩|⟨ha,hb⟩
      · omega
      · have val : x+1=2*(3^(2*e)+1) := by omega
        rw [val,oddPart_two] at ha
        exact False.elim (three_pow_add_one_not_pow_two (by omega) ha)
  · have hsmall : 3^(2*e)≤9 := Nat.pow_le_pow_right (by decide : 0<3) (show 2*e≤2 by omega)
    have hbd : x≤2*9+1 := adjacent_bound hx (by rcases hh with h|h <;> omega)
      (by rcases hh with h|h <;> omega)
    omega

private theorem eq_three_of_dvd {p k : ℕ} (hp : p.Prime) (h : 3 ∣ p^k) : p=3 :=
  ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow h)).symm

private theorem sq_three_nonzero {x : ℕ} (hx : ¬3 ∣ x) : x^2%3=1 :=
  (sq_three x).resolve_left (fun h => hx (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)))

private theorem small_special : ∀ x : Fin 20, Odd x.val →
    1<oddPart (2*x.val^2-2) →
    (Nat.sqrt (oddPart (2*x.val^2-2)))^2=oddPart (2*x.val^2-2) →
    (2*x.val^2-1).Prime → 2*x.val^2-1=577 := by
  decide +kernel

/-- The only prime whose two neighbours both have an odd prime number of
odd divisors. Equality of those two counts is unnecessary. -/
theorem odd_prime_counts_unique {p : ℕ} (hp : p.Prime)
    (h1 : (c (p-1)).Prime) (o1 : Odd (c (p-1)))
    (h2 : (c (p+1)).Prime) (o2 : Odd (c (p+1))) : p=577 := by
  have hp5 : 5≤p := by
    by_contra! h
    have hsmall : ∀ j : Fin 5, j.val.Prime → ¬ (c (j.val-1)).Prime := by decide +kernel
    exact hsmall ⟨p,h⟩ hp h1
  obtain ⟨s,e,hs,he,hminus⟩ := c_prime_odd_shape (by omega) h1 o1
  obtain ⟨t,f,ht,hf,hplus⟩ := c_prime_odd_shape (by omega) h2 o2
  have po := hp.eq_two_or_odd.resolve_left (by omega)
  by_cases h4 : p%4=3
  · have hlow := low_half (m:=p-1) (by omega)
    let x:=s^e
    change oddPart (p-1)=x^2 at hminus
    have peq : p=2*x^2+1 := by omega
    have xo : Odd x := by
      by_contra h
      obtain ⟨u,hu⟩ := (Nat.not_odd_iff_even.mp h).pow_of_ne_zero (show 2≠0 by decide)
      omega
    have x4 := odd_square_mod_four xo
    have hhigh := fourth (m:=p+1) (by omega)
    change oddPart (p+1)=(t^f)^2 at hplus
    have hy : x^2+1=2*(t^f)^2 := by omega
    by_cases h3 : 3 ∣ x
    · have x0 : x^2%3=0 := Nat.mod_eq_zero_of_dvd (dvd_pow h3 (by decide : 2≠0))
      rcases sq_three (t^f) with h|h <;> omega
    · have hxu := sq_three_nonzero h3
      have hd : 3 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
      omega
  · have hlow := low_half (m:=p+1) (by omega)
    let x:=t^f
    change oddPart (p+1)=x^2 at hplus
    have peq : p+1=2*x^2 := by omega
    have xo : Odd x := by
      by_contra h
      obtain ⟨u,hu⟩ := (Nat.not_odd_iff_even.mp h).pow_of_ne_zero (show 2≠0 by decide)
      omega
    have hx : 1<x := by
      by_contra! h
      interval_cases x <;> norm_num at peq
      omega
    have pm : p-1=2*((x-1)*(x+1)) := by
      have hmul : (x-1)*(x+1)+1=x^2 := by
        obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (show x≠0 by omega)
        rw [ha]; simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]; ring
      omega
    change oddPart (p-1)=(s^e)^2 at hminus
    rw [pm,oddPart_two,oddPart_mul (by omega) (by omega),←pow_mul] at hminus
    have bound : x≤19 := by
      by_cases h3 : 3 ∣ x
      · have ht3 := eq_three_of_dvd ht h3
        have hx3 : x=3^f := by dsimp [x]; rw [ht3]
        have hf3 : f<3 := by
          by_contra! h
          rcases one_factor hx hs hminus with ha|ha <;> rw [hx3] at ha
          · exact three_pow_sub_one_not_pow_two h ha
          · exact three_pow_add_one_not_pow_two (by omega) ha
        have h9 := Nat.pow_le_pow_right (by decide : 0<3) (show f≤2 by omega)
        norm_num at h9
        omega
      · have x3 := sq_three_nonzero h3
        have hd : 3 ∣ p-1 := by omega
        have dd := Nat.dvd_ordCompl_of_dvd_not_dvd (p:=2) hd (by decide : ¬2 ∣ 3)
        have hh : oddPart (p-1)=s^(e*2) := by
          rw [pm,oddPart_two,oddPart_mul (by omega) (by omega)]; exact hminus
        change 3 ∣ oddPart (p-1) at dd
        rw [hh] at dd
        have hs3 := eq_three_of_dvd hs dd
        apply adjacent_three_square_bound xo hx (e:=e)
        simpa [hs3,Nat.mul_comm] using hminus
    have pe : p=2*x^2-1 := by omega
    have hm : 2*x^2-2=p-1 := by omega
    have hodd : oddPart (2*x^2-2)=(s^e)^2 := by
      rw [hm,pm,oddPart_two,oddPart_mul (by omega) (by omega),←pow_mul]
      exact hminus
    have hsle := Nat.pow_le_pow_right hs.pos (show 1≤e by omega)
    rw [pow_one] at hsle
    have hs2 := hs.two_le
    exact pe.trans (small_special ⟨x,by omega⟩ xo
      (by change 1<oddPart (2*x^2-2);rw [hodd];nlinarith)
      (by change (Nat.sqrt (oddPart (2*x^2-2)))^2=oddPart (2*x^2-2);rw [hodd,Nat.sqrt_eq'])
      (pe ▸ hp))

/-- Both neighbours of the exceptional prime have exactly three odd divisors. -/
theorem exceptional_count : c 576=3 ∧ c 578=3 ∧ Nat.Prime 577 := by decide +kernel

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
theorem equal_odd_counts_pell {n : ℕ} (hn : 1<n) (he : c (n-1)=c (n+1))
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
theorem pell_coordinate {n : ℕ} (hn : 1<n) (he : c (n-1)=c (n+1))
    (ho : Odd (c (n-1))) : ∃ z : ℕ, n^2=2*z^2+1 := by
  obtain ⟨x,y,hq,h|h,_⟩ := equal_odd_counts_pell hn he ho
  · exact ⟨2*x*y,by rw [hq]; nlinarith [congrArg (fun a : ℕ => a^2) h]⟩
  · exact ⟨2*x*y,by rw [hq]; nlinarith [congrArg (fun a : ℕ => a^2) h]⟩

/-- The Pell sequence for X²−8Y²=1 enumerates every possible center of
the equal-odd-count problem; its fundamental unit is 3 + √8. -/
theorem equal_odd_counts_index {n : ℕ} (hn : 1<n) (he : c (n-1)=c (n+1))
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
private theorem count_of_factorization {n d a t : ℕ} (hn : n≠0)
    (he : n=2^a*d) (ho : ¬2 ∣ d) (hd : d.divisors.card=t) : c n=t := by
  rw [c_eq_card hn,he,Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two ho]
  exact hd

private theorem append_factor {p e m t : ℕ} (hp : p.Prime)
    (hco : p.Coprime m) (hm : m.divisors.card=t) :
    (p^e*m).divisors.card=(e+1)*t := by
  rw [(hco.pow_left e).card_divisors_mul,Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range,hm]

private theorem coord0 : Pell.pell (by decide : 1<3) 0=(1,0) := rfl

private theorem row1 : c (3-1)=1 ∧ c (3+1)=1 := by
  exact ⟨count_of_factorization (a:=1) (d:=1) (by decide) (by decide +kernel) (by decide +kernel)
      (by simp : (1:ℕ).divisors.card=1),
    count_of_factorization (a:=2) (d:=1) (by decide) (by decide +kernel) (by decide +kernel)
      (by simp : (1:ℕ).divisors.card=1)⟩

private theorem coord1 : Pell.pell (by decide : 1<3) 1=(3,1) := pell_next coord0

private theorem row2 : c (17-1)=1 ∧ c (17+1)=3 := by
  exact ⟨count_of_factorization (a:=4) (d:=1) (by decide) (by decide +kernel) (by decide +kernel)
      (by simp : (1:ℕ).divisors.card=1),
    count_of_factorization (a:=1) (d:=(3^2*1)) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=3) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))⟩

private theorem coord2 : Pell.pell (by decide : 1<3) 2=(17,6) := pell_next coord1

private theorem row3 : c (99-1)=3 ∧ c (99+1)=3 := by
  exact ⟨count_of_factorization (a:=1) (d:=(7^2*1)) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=7) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)),
    count_of_factorization (a:=2) (d:=(5^2*1)) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=5) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))⟩

private theorem coord3 : Pell.pell (by decide : 1<3) 3=(99,35) := pell_next coord2

private theorem row4 : c (577-1)=3 ∧ c (577+1)=3 := by
  exact ⟨count_of_factorization (a:=6) (d:=(3^2*1)) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=3) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)),
    count_of_factorization (a:=1) (d:=(17^2*1)) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=17) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))⟩

private theorem coord4 : Pell.pell (by decide : 1<3) 4=(577,204) := pell_next coord3

private theorem row5 : c (3363-1)=3 ∧ c (3363+1)=3 := by
  exact ⟨count_of_factorization (a:=1) (d:=(41^2*1)) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=41) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)),
    count_of_factorization (a:=2) (d:=(29^2*1)) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=29) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))⟩

private theorem coord5 : Pell.pell (by decide : 1<3) 5=(3363,1189) := pell_next coord4

private theorem row6 : c (19601-1)=9 ∧ c (19601+1)=15 := by
  exact ⟨count_of_factorization (a:=4) (d:=(5^2*(7^2*1))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=5) (e:=2) (m:=(7^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=7) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))),
    count_of_factorization (a:=1) (d:=(3^4*(11^2*1))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=3) (e:=4) (m:=(11^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=11) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)))⟩

private theorem coord6 : Pell.pell (by decide : 1<3) 6=(19601,6930) := pell_next coord5

private theorem row7 : c (114243-1)=3 ∧ c (114243+1)=5 := by
  exact ⟨count_of_factorization (a:=1) (d:=(239^2*1)) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=239) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)),
    count_of_factorization (a:=2) (d:=(13^4*1)) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=13) (e:=4) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))⟩

private theorem coord7 : Pell.pell (by decide : 1<3) 7=(114243,40391) := pell_next coord6

private theorem row8 : c (665857-1)=9 ∧ c (665857+1)=3 := by
  exact ⟨count_of_factorization (a:=8) (d:=(3^2*(17^2*1))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=3) (e:=2) (m:=(17^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=17) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))),
    count_of_factorization (a:=1) (d:=(577^2*1)) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=577) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))⟩

private theorem coord8 : Pell.pell (by decide : 1<3) 8=(665857,235416) := pell_next coord7

private theorem row9 : c (3880899-1)=9 ∧ c (3880899+1)=9 := by
  exact ⟨count_of_factorization (a:=1) (d:=(7^2*(199^2*1))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=7) (e:=2) (m:=(199^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=199) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))),
    count_of_factorization (a:=2) (d:=(5^2*(197^2*1))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=5) (e:=2) (m:=(197^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=197) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)))⟩

private theorem coord9 : Pell.pell (by decide : 1<3) 9=(3880899,1372105) := pell_next coord8

private theorem row10 : c (22619537-1)=9 ∧ c (22619537+1)=27 := by
  exact ⟨count_of_factorization (a:=4) (d:=(29^2*(41^2*1))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=29) (e:=2) (m:=(41^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=41) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))),
    count_of_factorization (a:=1) (d:=(3^2*(19^2*(59^2*1)))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=3) (e:=2) (m:=(19^2*(59^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=19) (e:=2) (m:=(59^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=59) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))))⟩

private theorem coord10 : Pell.pell (by decide : 1<3) 10=(22619537,7997214) := pell_next coord9

private theorem row11 : c (131836323-1)=9 ∧ c (131836323+1)=3 := by
  exact ⟨count_of_factorization (a:=1) (d:=(23^2*(353^2*1))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=23) (e:=2) (m:=(353^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=353) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))),
    count_of_factorization (a:=2) (d:=(5741^2*1)) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=5741) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))⟩

private theorem coord11 : Pell.pell (by decide : 1<3) 11=(131836323,46611179) := pell_next coord10

private theorem row12 : c (768398401-1)=135 ∧ c (768398401+1)=9 := by
  exact ⟨count_of_factorization (a:=6) (d:=(3^4*(5^2*(7^2*(11^2*1))))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=3) (e:=4) (m:=(5^2*(7^2*(11^2*1)))) (by norm_num) (by decide +kernel)
        (append_factor (p:=5) (e:=2) (m:=(7^2*(11^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=7) (e:=2) (m:=(11^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=11) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))))),
    count_of_factorization (a:=1) (d:=(17^2*(1153^2*1))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=17) (e:=2) (m:=(1153^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=1153) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)))⟩

private theorem coord12 : Pell.pell (by decide : 1<3) 12=(768398401,271669860) := pell_next coord11

private theorem row13 : c (4478554083-1)=9 ∧ c (4478554083+1)=3 := by
  exact ⟨count_of_factorization (a:=1) (d:=(79^2*(599^2*1))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=79) (e:=2) (m:=(599^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=599) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))),
    count_of_factorization (a:=2) (d:=(33461^2*1)) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=33461) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))⟩

private theorem coord13 : Pell.pell (by decide : 1<3) 13=(4478554083,1583407981) := pell_next coord12

private theorem row14 : c (26102926097-1)=15 ∧ c (26102926097+1)=27 := by
  exact ⟨count_of_factorization (a:=4) (d:=(13^4*(239^2*1))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=13) (e:=4) (m:=(239^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=239) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))),
    count_of_factorization (a:=1) (d:=(3^2*(113^2*(337^2*1)))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=3) (e:=2) (m:=(113^2*(337^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=113) (e:=2) (m:=(337^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=337) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))))⟩

private theorem coord14 : Pell.pell (by decide : 1<3) 14=(26102926097,9228778026) := pell_next coord13

private theorem row15 : c (152139002499-1)=45 ∧ c (152139002499+1)=45 := by
  exact ⟨count_of_factorization (a:=1) (d:=(7^2*(31^4*(41^2*1)))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=7) (e:=2) (m:=(31^4*(41^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=31) (e:=4) (m:=(41^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=41) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)))),
    count_of_factorization (a:=2) (d:=(5^4*(29^2*(269^2*1)))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=5) (e:=4) (m:=(29^2*(269^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=29) (e:=2) (m:=(269^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=269) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))))⟩

private theorem coord15 : Pell.pell (by decide : 1<3) 15=(152139002499,53789260175) := pell_next coord14

private theorem row16 : c (886731088897-1)=27 ∧ c (886731088897+1)=3 := by
  exact ⟨count_of_factorization (a:=10) (d:=(3^2*(17^2*(577^2*1)))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=3) (e:=2) (m:=(17^2*(577^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=17) (e:=2) (m:=(577^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=577) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)))),
    count_of_factorization (a:=1) (d:=(665857^2*1)) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=665857) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))⟩

private theorem coord16 : Pell.pell (by decide : 1<3) 16=(886731088897,313506783024) := pell_next coord15

private theorem row17 : c (5168247530883-1)=9 ∧ c (5168247530883+1)=9 := by
  exact ⟨count_of_factorization (a:=1) (d:=(103^2*(15607^2*1))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=103) (e:=2) (m:=(15607^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=15607) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))),
    count_of_factorization (a:=2) (d:=(137^2*(8297^2*1))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=137) (e:=2) (m:=(8297^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=8297) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)))⟩

private theorem coord17 : Pell.pell (by decide : 1<3) 17=(5168247530883,1827251437969) := pell_next coord16

private theorem row18 : c (30122754096401-1)=81 ∧ c (30122754096401+1)=189 := by
  exact ⟨count_of_factorization (a:=4) (d:=(5^2*(7^2*(197^2*(199^2*1))))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=5) (e:=2) (m:=(7^2*(197^2*(199^2*1)))) (by norm_num) (by decide +kernel)
        (append_factor (p:=7) (e:=2) (m:=(197^2*(199^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=197) (e:=2) (m:=(199^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=199) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))))),
    count_of_factorization (a:=1) (d:=(3^6*(11^2*(73^2*(179^2*1))))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=3) (e:=6) (m:=(11^2*(73^2*(179^2*1)))) (by norm_num) (by decide +kernel)
        (append_factor (p:=11) (e:=2) (m:=(73^2*(179^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=73) (e:=2) (m:=(179^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=179) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)))))⟩

private theorem coord18 : Pell.pell (by decide : 1<3) 18=(30122754096401,10650001844790) := pell_next coord17

private theorem row19 : c (175568277047523-1)=3 ∧ c (175568277047523+1)=9 := by
  exact ⟨count_of_factorization (a:=1) (d:=(9369319^2*1)) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=9369319) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)),
    count_of_factorization (a:=2) (d:=(37^2*(179057^2*1))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=37) (e:=2) (m:=(179057^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=179057) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)))⟩

private theorem coord19 : Pell.pell (by decide : 1<3) 19=(175568277047523,62072759630771) := pell_next coord18

private theorem row20 : c (1023286908188737-1)=243 ∧ c (1023286908188737+1)=27 := by
  exact ⟨count_of_factorization (a:=6) (d:=(3^2*(19^2*(29^2*(41^2*(59^2*1)))))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=3) (e:=2) (m:=(19^2*(29^2*(41^2*(59^2*1))))) (by norm_num) (by decide +kernel)
        (append_factor (p:=19) (e:=2) (m:=(29^2*(41^2*(59^2*1)))) (by norm_num) (by decide +kernel)
        (append_factor (p:=29) (e:=2) (m:=(41^2*(59^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=41) (e:=2) (m:=(59^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=59) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)))))),
    count_of_factorization (a:=1) (d:=(17^2*(241^2*(5521^2*1)))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=17) (e:=2) (m:=(241^2*(5521^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=241) (e:=2) (m:=(5521^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=5521) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))))⟩

private theorem coord20 : Pell.pell (by decide : 1<3) 20=(1023286908188737,361786555939836) := pell_next coord19

private theorem row21 : c (5964153172084899-1)=45 ∧ c (5964153172084899+1)=45 := by
  exact ⟨count_of_factorization (a:=1) (d:=(7^4*(239^2*(4663^2*1)))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=7) (e:=4) (m:=(239^2*(4663^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=239) (e:=2) (m:=(4663^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=4663) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)))),
    count_of_factorization (a:=2) (d:=(5^2*(13^4*(45697^2*1)))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=5) (e:=2) (m:=(13^4*(45697^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=13) (e:=4) (m:=(45697^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=45697) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))))⟩

private theorem coord21 : Pell.pell (by decide : 1<3) 21=(5964153172084899,2108646576008245) := pell_next coord20

private theorem row22 : c (34761632124320657-1)=27 ∧ c (34761632124320657+1)=81 := by
  exact ⟨count_of_factorization (a:=4) (d:=(23^2*(353^2*(5741^2*1)))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=23) (e:=2) (m:=(353^2*(5741^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=353) (e:=2) (m:=(5741^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=5741) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)))),
    count_of_factorization (a:=1) (d:=(3^2*(43^2*(89^2*(11483^2*1))))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=3) (e:=2) (m:=(43^2*(89^2*(11483^2*1)))) (by norm_num) (by decide +kernel)
        (append_factor (p:=43) (e:=2) (m:=(89^2*(11483^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=89) (e:=2) (m:=(11483^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=11483) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)))))⟩

private theorem coord22 : Pell.pell (by decide : 1<3) 22=(34761632124320657,12290092900109634) := pell_next coord21

private theorem row23 : c (202605639573839043-1)=9 ∧ c (202605639573839043+1)=9 := by
  exact ⟨count_of_factorization (a:=1) (d:=(47^2*(6771937^2*1))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=47) (e:=2) (m:=(6771937^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=6771937) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))),
    count_of_factorization (a:=2) (d:=(229^2*(982789^2*1))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=229) (e:=2) (m:=(982789^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=982789) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)))⟩

private theorem coord23 : Pell.pell (by decide : 1<3) 23=(202605639573839043,71631910824649559) := pell_next coord22

private theorem row24 : c (1180872205318713601-1)=1215 ∧ c (1180872205318713601+1)=27 := by
  exact ⟨count_of_factorization (a:=8) (d:=(3^4*(5^2*(7^2*(11^2*(17^2*(1153^2*1))))))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=3) (e:=4) (m:=(5^2*(7^2*(11^2*(17^2*(1153^2*1)))))) (by norm_num) (by decide +kernel)
        (append_factor (p:=5) (e:=2) (m:=(7^2*(11^2*(17^2*(1153^2*1))))) (by norm_num) (by decide +kernel)
        (append_factor (p:=7) (e:=2) (m:=(11^2*(17^2*(1153^2*1)))) (by norm_num) (by decide +kernel)
        (append_factor (p:=11) (e:=2) (m:=(17^2*(1153^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=17) (e:=2) (m:=(1153^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=1153) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))))))),
    count_of_factorization (a:=1) (d:=(97^2*(577^2*(13729^2*1)))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=97) (e:=2) (m:=(577^2*(13729^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=577) (e:=2) (m:=(13729^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=13729) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))))⟩

private theorem coord24 : Pell.pell (by decide : 1<3) 24=(1180872205318713601,417501372047787720) := pell_next coord23

private theorem row25 : c (6882627592338442563-1)=9 ∧ c (6882627592338442563+1)=27 := by
  exact ⟨count_of_factorization (a:=1) (d:=(41^2*(45245801^2*1))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=41) (e:=2) (m:=(45245801^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=45245801) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))),
    count_of_factorization (a:=2) (d:=(29^2*(1549^2*(29201^2*1)))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=29) (e:=2) (m:=(1549^2*(29201^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=1549) (e:=2) (m:=(29201^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=29201) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))))⟩

private theorem coord25 : Pell.pell (by decide : 1<3) 25=(6882627592338442563,2433376321462076761) := pell_next coord24

private theorem row26 : c (40114893348711941777-1)=27 ∧ c (40114893348711941777+1)=27 := by
  exact ⟨count_of_factorization (a:=4) (d:=(79^2*(599^2*(33461^2*1)))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=79) (e:=2) (m:=(599^2*(33461^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=599) (e:=2) (m:=(33461^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=33461) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1)))),
    count_of_factorization (a:=1) (d:=(3^2*(22307^2*(66923^2*1)))) (by decide) (by decide +kernel) (by decide +kernel)
      (append_factor (p:=3) (e:=2) (m:=(22307^2*(66923^2*1))) (by norm_num) (by decide +kernel)
        (append_factor (p:=22307) (e:=2) (m:=(66923^2*1)) (by norm_num) (by decide +kernel)
        (append_factor (p:=66923) (e:=2) (m:=1) (by norm_num) (by decide +kernel)
        (by simp : (1:ℕ).divisors.card=1))))⟩

private theorem coord26 : Pell.pell (by decide : 1<3) 26=(40114893348711941777,14182756556724672846) := pell_next coord25

/-- The following ten centers are exactly the terms of A276188 through
40,114,893,348,711,941,777. In particular its fifth term is 3,880,899, below
the lower bound of 10^10 previously reported in the entry. -/
theorem first_ten {n : ℕ} (hn : 1<n) (hb : n≤40114893348711941777) :
    (c (n-1)=c (n+1) ∧ Odd (c (n-1))) ↔
    n ∈ ([3, 99, 577, 3363, 3880899, 152139002499, 5168247530883, 5964153172084899, 202605639573839043, 40114893348711941777] : List ℕ) := by
  constructor
  · rintro ⟨he,ho⟩
    obtain ⟨k,hk⟩ := equal_odd_counts_index hn he ho
    have hu : k≤26 := by
      by_contra! h
      have hh := pell_increases h
      change (Pell.pell (by decide : 1<3) 26).1 < Pell.xn (by decide : 1<3) k at hh
      rw [coord26] at hh
      change 40114893348711941777 < Pell.xn (by decide : 1<3) k at hh
      omega
    interval_cases k
    · change n=1 at hk;omega
    · change n=(Pell.pell (by decide : 1<3) 1).1 at hk
      rw [coord1] at hk
      change n=3 at hk
      subst n
      decide +kernel
    · change n=(Pell.pell (by decide : 1<3) 2).1 at hk
      rw [coord2] at hk
      change n=17 at hk
      subst n
      rw [row2.1,row2.2] at he
      contradiction
    · change n=(Pell.pell (by decide : 1<3) 3).1 at hk
      rw [coord3] at hk
      change n=99 at hk
      subst n
      decide +kernel
    · change n=(Pell.pell (by decide : 1<3) 4).1 at hk
      rw [coord4] at hk
      change n=577 at hk
      subst n
      decide +kernel
    · change n=(Pell.pell (by decide : 1<3) 5).1 at hk
      rw [coord5] at hk
      change n=3363 at hk
      subst n
      decide +kernel
    · change n=(Pell.pell (by decide : 1<3) 6).1 at hk
      rw [coord6] at hk
      change n=19601 at hk
      subst n
      rw [row6.1,row6.2] at he
      contradiction
    · change n=(Pell.pell (by decide : 1<3) 7).1 at hk
      rw [coord7] at hk
      change n=114243 at hk
      subst n
      rw [row7.1,row7.2] at he
      contradiction
    · change n=(Pell.pell (by decide : 1<3) 8).1 at hk
      rw [coord8] at hk
      change n=665857 at hk
      subst n
      rw [row8.1,row8.2] at he
      contradiction
    · change n=(Pell.pell (by decide : 1<3) 9).1 at hk
      rw [coord9] at hk
      change n=3880899 at hk
      subst n
      decide +kernel
    · change n=(Pell.pell (by decide : 1<3) 10).1 at hk
      rw [coord10] at hk
      change n=22619537 at hk
      subst n
      rw [row10.1,row10.2] at he
      contradiction
    · change n=(Pell.pell (by decide : 1<3) 11).1 at hk
      rw [coord11] at hk
      change n=131836323 at hk
      subst n
      rw [row11.1,row11.2] at he
      contradiction
    · change n=(Pell.pell (by decide : 1<3) 12).1 at hk
      rw [coord12] at hk
      change n=768398401 at hk
      subst n
      rw [row12.1,row12.2] at he
      contradiction
    · change n=(Pell.pell (by decide : 1<3) 13).1 at hk
      rw [coord13] at hk
      change n=4478554083 at hk
      subst n
      rw [row13.1,row13.2] at he
      contradiction
    · change n=(Pell.pell (by decide : 1<3) 14).1 at hk
      rw [coord14] at hk
      change n=26102926097 at hk
      subst n
      rw [row14.1,row14.2] at he
      contradiction
    · change n=(Pell.pell (by decide : 1<3) 15).1 at hk
      rw [coord15] at hk
      change n=152139002499 at hk
      subst n
      decide +kernel
    · change n=(Pell.pell (by decide : 1<3) 16).1 at hk
      rw [coord16] at hk
      change n=886731088897 at hk
      subst n
      rw [row16.1,row16.2] at he
      contradiction
    · change n=(Pell.pell (by decide : 1<3) 17).1 at hk
      rw [coord17] at hk
      change n=5168247530883 at hk
      subst n
      decide +kernel
    · change n=(Pell.pell (by decide : 1<3) 18).1 at hk
      rw [coord18] at hk
      change n=30122754096401 at hk
      subst n
      rw [row18.1,row18.2] at he
      contradiction
    · change n=(Pell.pell (by decide : 1<3) 19).1 at hk
      rw [coord19] at hk
      change n=175568277047523 at hk
      subst n
      rw [row19.1,row19.2] at he
      contradiction
    · change n=(Pell.pell (by decide : 1<3) 20).1 at hk
      rw [coord20] at hk
      change n=1023286908188737 at hk
      subst n
      rw [row20.1,row20.2] at he
      contradiction
    · change n=(Pell.pell (by decide : 1<3) 21).1 at hk
      rw [coord21] at hk
      change n=5964153172084899 at hk
      subst n
      decide +kernel
    · change n=(Pell.pell (by decide : 1<3) 22).1 at hk
      rw [coord22] at hk
      change n=34761632124320657 at hk
      subst n
      rw [row22.1,row22.2] at he
      contradiction
    · change n=(Pell.pell (by decide : 1<3) 23).1 at hk
      rw [coord23] at hk
      change n=202605639573839043 at hk
      subst n
      decide +kernel
    · change n=(Pell.pell (by decide : 1<3) 24).1 at hk
      rw [coord24] at hk
      change n=1180872205318713601 at hk
      subst n
      rw [row24.1,row24.2] at he
      contradiction
    · change n=(Pell.pell (by decide : 1<3) 25).1 at hk
      rw [coord25] at hk
      change n=6882627592338442563 at hk
      subst n
      rw [row25.1,row25.2] at he
      contradiction
    · change n=(Pell.pell (by decide : 1<3) 26).1 at hk
      rw [coord26] at hk
      change n=40114893348711941777 at hk
      subst n
      decide +kernel
  · intro hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨row1.1.trans row1.2.symm,by rw [row1.1];decide⟩
    · exact ⟨row3.1.trans row3.2.symm,by rw [row3.1];decide⟩
    · exact ⟨row4.1.trans row4.2.symm,by rw [row4.1];decide⟩
    · exact ⟨row5.1.trans row5.2.symm,by rw [row5.1];decide⟩
    · exact ⟨row9.1.trans row9.2.symm,by rw [row9.1];decide⟩
    · exact ⟨row15.1.trans row15.2.symm,by rw [row15.1];decide⟩
    · exact ⟨row17.1.trans row17.2.symm,by rw [row17.1];decide⟩
    · exact ⟨row21.1.trans row21.2.symm,by rw [row21.1];decide⟩
    · exact ⟨row23.1.trans row23.2.symm,by rw [row23.1];decide⟩
    · exact ⟨row26.1.trans row26.2.symm,by rw [row26.1];decide⟩

/-- The first omitted center has nine odd divisors at each neighbour. -/
theorem omitted_term : c (3880899-1)=9 ∧ c (3880899+1)=9 := row9

private theorem oddPart_of_odd {m : ℕ} (hm : Odd m) : oddPart m=m :=
  (Nat.ordCompl_eq_self_iff_zero_or_not_dvd m Nat.prime_two).mpr
    (Or.inr (fun h => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h)))

private theorem three_times_power {n : ℕ} (hn : 0<n) (hd : 3 ∣ n) (hp : (oddPart n).Prime) :
    n=3*2^n.factorization 2 := by
  have hh : 3 ∣ oddPart n := Nat.dvd_ordCompl_of_dvd_not_dvd hd (by decide : ¬2 ∣ 3)
  have he : oddPart n=3 := ((hp.eq_one_or_self_of_dvd _ hh).resolve_left (by decide)).symm
  simpa only [he] using (oddPart_mul_pow_two (m:=n) (by omega)).symm

/-- Prime centers with two odd divisors at each adjacent integer give two
ordinary prime-pair problems. -/
theorem prime_center {p : ℕ} (hp : p.Prime) (hb : 13<p)
    (hm : c (p-1)=2) (ha : c (p+1)=2) :
    (∃ k : ℕ, p=6*2^k+1 ∧ (3*2^k+1).Prime ∧ (6*2^k+1).Prime) ∨
    (∃ k : ℕ, p=6*2^k-1 ∧ (3*2^k-1).Prime ∧ (6*2^k-1).Prime) := by
  have hminus := c_two_shape (by omega : p-1≠0) hm
  have hplus := c_two_shape (by omega : p+1≠0) ha
  change (oddPart (p-1)).Prime at hminus
  change (oddPart (p+1)).Prime at hplus
  have hn3 : ¬3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have scale (n : ℕ) (hn : 12<n) (hd : 3 ∣ n) (hprime : (oddPart n).Prime) :
      ∃ k : ℕ, 0<k ∧ n=6*2^k := by
    let a:=n.factorization 2
    have he : n=3*2^a := three_times_power (by omega) hd hprime
    have h2 : 2≤a := by
      by_contra! h
      interval_cases a <;> norm_num at he <;> omega
    refine ⟨a-1,by omega,?_⟩
    rw [show a=(a-1)+1 by omega,pow_succ] at he
    omega
  rcases (show 3 ∣ p-1 ∨ 3 ∣ p+1 by omega) with hd|hd
  · obtain ⟨k,hk,hval⟩ := scale (p-1) (by omega) hd hminus
    have ev : Even (2^k : ℕ) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨t,he⟩ := ev
    have hsplit : p+1=2*(3*2^k+1) := by omega
    have ho : Odd (3*2^k+1) := ⟨3*t,by omega⟩
    rw [hsplit,oddPart_two,oddPart_of_odd ho] at hplus
    exact Or.inl ⟨k,by omega,hplus,by simpa only [show 6*2^k+1=p by omega] using hp⟩
  · obtain ⟨k,hk,hval⟩ := scale (p+1) (by omega) hd hplus
    have ev : Even (2^k : ℕ) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨t,he⟩ := ev
    have hpos : 0<2^k := by positivity
    have hsplit : p-1=2*(3*2^k-1) := by omega
    have ho : Odd (3*2^k-1) := ⟨3*t-1,by omega⟩
    rw [hsplit,oddPart_two,oddPart_of_odd ho] at hminus
    exact Or.inr ⟨k,by omega,hminus,by simpa only [show 6*2^k-1=p by omega] using hp⟩

/-- Every even center above 13 is three times a power of two, with twin
prime neighbours. -/
theorem even_center {n : ℕ} (hb : 13<n) (he : Even n) (hm : c (n-1)=2)
    (hn : c n=2) (ha : c (n+1)=2) :
    ∃ k : ℕ, n=3*2^k ∧ (3*2^k-1).Prime ∧ (3*2^k+1).Prime := by
  have hminus := c_two_shape (by omega : n-1≠0) hm
  have hplus := c_two_shape (by omega : n+1≠0) ha
  change (oddPart (n-1)).Prime at hminus
  change (oddPart (n+1)).Prime at hplus
  have hpar := Nat.even_iff.mp he
  rw [oddPart_of_odd (Nat.odd_iff.mpr (by omega) : Odd (n-1))] at hminus
  rw [oddPart_of_odd (Nat.odd_iff.mpr (by omega) : Odd (n+1))] at hplus
  have h3 : 3 ∣ n := by
    by_contra h
    have h0 : n%3≠0 := fun hh => h (Nat.dvd_of_mod_eq_zero hh)
    have de := Nat.div_add_mod n 3
    have hd : 3 ∣ n-1 ∨ 3 ∣ n+1 := by
      by_cases h1 : n%3=1
      · exact Or.inl ⟨n/3,by omega⟩
      · exact Or.inr ⟨n/3+1,by omega⟩
    rcases hd with hd|hd
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hminus).mp hd
      omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hplus).mp hd
      omega
  have hs := three_times_power (by omega : 0<n) h3 (c_two_shape (by omega) hn)
  exact ⟨_,hs,by rwa [←hs],by rwa [←hs]⟩

/-- The remaining equality problem along the Pell sequence X²−8Y²=1.
The pairs for indices up to 26 are determined by first_ten. -/
def H1 : Prop := {k : ℕ | 27≤k ∧
  c (Pell.xn (by decide : 1<3) k-1)=c (Pell.xn (by decide : 1<3) k+1)}.Finite

/-- Exponents for the two prime-pair problems at an odd center. -/
def H2 : Prop := {k : ℕ | ((3*2^k+1).Prime ∧ (6*2^k+1).Prime) ∨
  ((3*2^k-1).Prime ∧ (6*2^k-1).Prime)}.Finite

/-- Twin primes on either side of three times a power of two. -/
def H3 : Prop := {k : ℕ | (3*2^k-1).Prime ∧ (3*2^k+1).Prime}.Finite

section Consequences

private theorem finite_prime_centers (h : H2) :
    {p : ℕ | p.Prime ∧ c (p-1)=2 ∧ c (p+1)=2}.Finite := by
  let S := {k : ℕ | ((3*2^k+1).Prime ∧ (6*2^k+1).Prime) ∨
    ((3*2^k-1).Prime ∧ (6*2^k-1).Prime)}
  have hs : S.Finite := h
  apply ((Set.finite_Iic 13).union ((hs.image fun k => 6*2^k+1).union
    (hs.image fun k => 6*2^k-1))).subset
  rintro p ⟨hp,hm,ha⟩
  by_cases hb : p≤13
  · exact Or.inl hb
  · rcases prime_center hp (by omega) hm ha with ⟨k,he,hp⟩|⟨k,he,hp⟩
    · exact Or.inr (Or.inl ⟨k,Or.inl hp,he.symm⟩)
    · exact Or.inr (Or.inr ⟨k,Or.inr hp,he.symm⟩)

/-- The three original finiteness claims follow from the Pell pairs and the
three sparse prime-pair families. The exceptional odd-prime count is 3 at 577. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a275418.main := by
  intro h1 h2 h3
  have hp := finite_prime_centers h2
  refine ⟨?_,?_,?_⟩
  · apply (((Set.finite_Iic 26).union h1).image (Pell.xn (by decide : 1<3))).subset
    rintro n ⟨hn,he,ho⟩
    obtain ⟨k,hk⟩ := equal_odd_counts_index hn he ho
    refine ⟨k,?_,hk.symm⟩
    by_cases h : k≤26
    · exact Or.inl h
    · exact Or.inr ⟨by omega,hk ▸ he⟩
  · apply ((Set.finite_Iic 13).union (hp.union (h3.image fun k => 3*2^k))).subset
    rintro n ⟨_,hm,hn,ha⟩
    by_cases hle : n≤13
    · exact Or.inl hle
    · right
      rcases Nat.even_or_odd n with he|ho
      · obtain ⟨k,hq,hb⟩ := even_center (by omega) he hm hn ha
        exact Or.inr ⟨k,hb,hq.symm⟩
      · have hprime := c_two_shape (by omega : n≠0) hn
        change (oddPart n).Prime at hprime
        rw [oddPart_of_odd ho] at hprime
        exact Or.inl ⟨hprime,hm,ha⟩
  · apply (hp.union (Set.finite_singleton 577)).subset
    rintro p ⟨hpp,he,hprime⟩
    rcases hprime.eq_two_or_odd with h|h
    · exact Or.inl ⟨hpp,h,he ▸ h⟩
    · exact Or.inr (odd_prime_counts_unique hpp hprime (Nat.odd_iff.mpr h) (he ▸ hprime)
        (he ▸ Nat.odd_iff.mpr h))

end Consequences

end OMA.R_oeis_a275418_R1
