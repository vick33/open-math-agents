import OMAReductions.R_oeis_a275598_R1

/-! H3 of @Value-DD’s A275598 reduction. Factoring x²−1 shows that one
neighbour of x is a power of two. The other carries the full odd part 3^(2e);
the modulo-eight bounds force x≤19, leaving x=17 and 576. Credit: @vick33.
-/
namespace A275598H3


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


private theorem exact_small : ∀ x : Fin 20, Odd x.val →
    1<oddPart (2*x.val^2-2) →
    (Nat.sqrt (oddPart (2*x.val^2-2)))^2=oddPart (2*x.val^2-2) →
    2*x.val^2-2=576 := by decide +kernel

theorem solve : OMA.R_oeis_a275598_R1.H3 := by
  intro q a b u hq hq3 hu hu2 ha hb h
  let e := (q-1)/2
  have he : 0<e := by dsimp [e];omega
  have hqodd := hq.eq_two_or_odd.resolve_left (by omega)
  have heq : q-1=2*e := by dsimp [e];omega
  let x:=u^e
  have hxodd : Odd x := (Nat.odd_iff.mpr (hu.eq_two_or_odd.resolve_left hu2)).pow
  have hxu : u ≤ x := by
    simpa [x] using (Nat.pow_le_pow_right hu.pos (show 1≤e by omega))
  have hx1 : 1<x := lt_of_lt_of_le hu.one_lt hxu
  rw [heq] at h ⊢
  have hpow : u^(2*e)=x^2 := by rw [Nat.mul_comm 2 e,pow_mul]
  rw [hpow] at h
  by_cases hb1 : b=1
  · rw [hb1,pow_one] at h
    have hmul : (x-1)*(x+1)+1=x^2 := by
      obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show x≠0 by omega)
      rw [hi]; simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]; ring
    have hval : 2^a*3^(2*e)=2*((x-1)*(x+1)) := by omega
    have hor : oddPart (2^a*3^(2*e))=3^(2*e) :=
      Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two
        (fun hd => (Nat.not_even_iff_odd.mpr ((by decide : Odd (3:ℕ)).pow : Odd (3^(2*e))))
          (even_iff_two_dvd.mpr hd))
    have hprod := hor
    rw [hval,oddPart_two,oddPart_mul (by omega) (by omega)] at hprod
    have h19 := adjacent_three_square_bound hxodd hx1 hprod
    have hv : 2*x^2-2=2^a*3^(2*e) := by omega
    have ho : oddPart (2*x^2-2)=(3^e)^2 := by
      rw [hv,hor,Nat.mul_comm 2 e,pow_mul]
    have h3e : 3≤3^e := by
      exact Nat.pow_le_pow_right (by decide : 0<3) (show 1≤e by omega)
    rw [←hv]
    exact exact_small ⟨x,by omega⟩ hxodd (by change 1<oddPart (2*x^2-2);rw [ho];nlinarith)
      (by change (Nat.sqrt (oddPart (2*x^2-2)))^2=oddPart (2*x^2-2);rw [ho,Nat.sqrt_eq'])
  · have hb2 : 2≤b := by omega
    have hd4 : 4 ∣ 2^b*x^2 := (Nat.pow_dvd_pow 2 hb2).mul_right _
    have ha1 : a=1 := by
      by_contra hna
      have hd : 4 ∣ 2^a*3^(2*e) := (Nat.pow_dvd_pow 2 (show 2≤a by omega)).mul_right _
      omega
    rw [ha1,pow_one] at h ⊢
    have hmod : 3^(2*e)%4=1 := by rw [pow_mul,Nat.pow_mod];norm_num
    have hb' : b=2 := by
      by_contra hn
      have hd : 8 ∣ 2^b*x^2 := (Nat.pow_dvd_pow 2 (show 3≤b by omega)).mul_right _
      omega
    rw [hb'] at h
    have h0 : 3^(2*e)%3=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
    rcases sq_three x with hx|hx <;> omega

end A275598H3

theorem OMA.solution : OMA.R_oeis_a275598_R1.H3 := A275598H3.solve
