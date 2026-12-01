import Mathlib
open Finset
namespace OMA.OmegaRange

private theorem product_ratio (n : ℕ) (hn : 0<n) :
    (n:ℝ)/(n.totient:ℝ) = ∏p∈n.primeFactors,(p:ℝ)/((p:ℝ)-1) := by
  have ht := Nat.totient_mul_prod_primeFactors n
  have den (p:ℕ) (hp:p∈n.primeFactors) : (1:ℝ)<p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have pos : 0 < ∏p∈n.primeFactors, ((p:ℝ)-1) :=
    prod_pos (fun p hp => by have := den p hp;linarith)
  have st : (n.totient:ℝ)*(∏p∈n.primeFactors,(p:ℝ))=
      (n:ℝ)*(∏p∈n.primeFactors,((p:ℝ)-1)) := by
    have H := congrArg (fun t:ℕ => (t:ℝ)) ht
    push_cast at H
    convert H using 2
    exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.one_le_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt),Nat.cast_one]
  rw [prod_div_distrib,div_eq_div_iff (by exact_mod_cast (Nat.totient_pos.mpr hn).ne') pos.ne']
  nlinarith only [st]

private theorem local_bound (K : ℕ) (p : ℕ) (hp : p.Prime) :
    ((p:ℝ)/((p:ℝ)-1))^K ≤ 1 + (2:ℝ)^(K+1)/(p:ℝ) := by
  have pl : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pp : (0:ℝ)<p := by linarith
  let t : ℝ := 1/((p:ℝ)-1)
  have t0 : 0 ≤ t := by dsimp [t];exact one_div_nonneg.mpr (by linarith)
  have t1 : t ≤ 1 := by dsimp [t];apply (div_le_iff₀ (by linarith)).mpr;linarith
  have a : ∀j:ℕ,(1+t)^j ≤ 1+((2:ℝ)^j-1)*t := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,pow_succ]
      have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+t by linarith)
      have u : 0 ≤ (2:ℝ)^j-1 := by have := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=j);linarith
      have v := mul_nonneg u (mul_nonneg t0 (sub_nonneg.mpr t1))
      nlinarith only [h,v]
  have e : (p:ℝ)/((p:ℝ)-1)=1+t := by
    dsimp [t]
    field_simp [show (p:ℝ)-1≠0 by linarith]
    ring
  have tt : t ≤ 2/(p:ℝ) := by
    dsimp [t]
    apply (div_le_div_iff₀ (by linarith) pp).mpr
    linarith
  rw [e]
  calc
    (1+t)^K ≤ 1+((2:ℝ)^K-1)*t := a K
    _ ≤ 1+(2:ℝ)^K*t := by nlinarith
    _ ≤ 1+(2:ℝ)^K*(2/p) := by gcongr
    _ = _ := by rw [pow_succ];ring

/-- Finite upper Euler-product estimate. A prime set S divides an integer
at every member exactly when its squarefree product divides that integer. -/
private theorem average_product (U : Finset ℕ) (up : ∀p∈U,p.Prime)
    (w : ℕ → ℝ) (wp : ∀p,0 ≤ w p) (N:ℕ) :
    (∑n∈Ioc 0 N, ∏p∈U.filter (fun p => p∣n), (1+w p)) ≤
      N * ∏p∈U, (1+w p/p) := by
  classical
  let I := Ioc 0 N
  let v (S:Finset ℕ) := ∏p∈S,w p
  let d (S:Finset ℕ) := ∏p∈S,p
  have vp (S:Finset ℕ) : 0 ≤ v S := prod_nonneg (fun p _ => wp p)
  have per (n:ℕ) :
      (∏p∈U.filter (fun p => p∣n), (1+w p)) ≤
      ∑S∈U.powerset, if d S∣n then v S else 0 := by
    rw [prod_one_add]
    let B := U.filter (fun p => p∣n)
    have hsub : B.powerset ⊆ U.powerset := powerset_mono.mpr (filter_subset _ _)
    calc
      _ = ∑S∈B.powerset, if d S∣n then v S else 0 := by
        apply sum_congr rfl
        intro S hS
        have ss := mem_powerset.mp hS
        have pS (p) (hp:p∈S) := up p (mem_filter.mp (ss hp)).1
        have hd : d S∣n := Finset.prod_dvd_of_isRelPrime
          (fun i hi j hj ne => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pS i hi) (pS j hj)).mpr ne))
          (fun p hp => (mem_filter.mp (ss hp)).2)
        simp [hd,v]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
        (fun S _ _ => by split_ifs <;> first | exact vp S | exact le_rfl)
  have each (S:Finset ℕ) :
      (∑n∈I, if d S∣n then v S else 0) ≤ (N:ℝ)*(v S/(d S:ℝ)) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
    calc
      (↑(N/d S):ℝ)*v S ≤ ((N:ℝ)/d S)*v S :=
        mul_le_mul_of_nonneg_right Nat.cast_div_le (vp S)
      _ = _ := by ring
  calc
    _ ≤ ∑n∈I,∑S∈U.powerset, if d S∣n then v S else 0 := sum_le_sum (fun n _ => per n)
    _ = ∑S∈U.powerset,∑n∈I, if d S∣n then v S else 0 := sum_comm
    _ ≤ ∑S∈U.powerset, (N:ℝ)*(v S/(d S:ℝ)) := sum_le_sum (fun S _ => each S)
    _ = _ := by
      rw [←mul_sum,prod_one_add]
      congr 1
      apply sum_congr rfl
      intro S _
      simp [v,d,prod_div_distrib]

private theorem euler_budget (C : ℝ) (Cp : 0 ≤ C) :
    ∃ B : ℝ, ∀ U : Finset ℕ, (∏p∈U,(1+(C/p)/p)) ≤ B := by
  let g (p:ℕ) : ℝ := ((p:ℝ)^2)⁻¹
  have sm : Summable g := by
    have H := Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1)
    convert H using 1
    funext p
    dsimp [g]
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
    norm_num
  refine ⟨Real.exp (C*∑'p:ℕ,g p),?_⟩
  intro U
  have term (p:ℕ) : (C/p)/p=C*g p := by dsimp [g];ring
  simp_rw [term]
  calc
    _ ≤ ∏p∈U,Real.exp (C*g p) := prod_le_prod
      (fun p _ => by dsimp [g];positivity)
      (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (C*g p))
    _ = Real.exp (C*∑p∈U,g p) := by rw [←Real.exp_sum,mul_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Summable.sum_le_tsum U (fun p _ => by dsimp [g];positivity) sm) Cp)

/-- The ceil convention matches H3 of the official reduction. This
elementary mean estimate is internalized without a number-theoretic input. -/
theorem mean_singular (K:ℕ) : ∃ B:ℕ,∀ N : ℕ,
    (∑h∈Icc 1 N,⌈((h:ℝ)/h.totient)^K⌉₊) ≤ B*N := by
  classical
  let C : ℝ := 2^(K+1)
  have Cp : 0 ≤ C := by dsimp [C];positivity
  obtain ⟨B,hB⟩ := euler_budget C Cp
  refine ⟨⌈B+1⌉₊,?_⟩
  intro N
  let U := (Icc 1 N).filter Nat.Prime
  let I := Ioc 0 N
  have he : Icc 1 N=I := by ext n;simp [I];omega
  have hU (p:ℕ) (hp:p∈U) : p.Prime := (mem_filter.mp hp).2
  have rad (h:ℕ) (hh:h∈I) :
      U.filter (fun p => p∣h)=h.primeFactors := by
    ext p
    have hp := (mem_Ioc.mp hh).1
    simp only [U,mem_filter,mem_Icc,Nat.mem_primeFactors_of_ne_zero hp.ne']
    constructor
    · exact fun H => ⟨H.1.2,H.2⟩
    · intro H
      exact ⟨⟨⟨H.1.one_lt.le,(Nat.le_of_dvd hp H.2).trans (mem_Ioc.mp hh).2⟩,H.1⟩,H.2⟩
  have per (h:ℕ) (hh:h∈I) : ((h:ℝ)/h.totient)^K ≤
      ∏p∈U.filter (fun p => p∣h), (1+C/p) := by
    rw [rad h hh,product_ratio h (mem_Ioc.mp hh).1,←prod_pow]
    apply prod_le_prod _ (fun p hp => local_bound K p (Nat.prime_of_mem_primeFactors hp))
    intro p hp
    have hpp : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    positivity
  have av := average_product U hU (fun p => C/p) (fun p => div_nonneg Cp (Nat.cast_nonneg _)) N
  have hs : (∑h∈I,((h:ℝ)/h.totient)^K) ≤ N*B :=
    ((sum_le_sum per).trans av).trans (mul_le_mul_of_nonneg_left (hB U) (Nat.cast_nonneg _))
  rw [he]
  have hn := Nat.le_ceil (B+1)
  have hc : ((∑h∈I,⌈((h:ℝ)/h.totient)^K⌉₊):ℝ) ≤ (⌈B+1⌉₊:ℝ)*N := calc
    _ = ∑h∈I,(⌈((h:ℝ)/h.totient)^K⌉₊:ℝ) := by rfl
    _ ≤ ∑h∈I,(((h:ℝ)/h.totient)^K+1) :=
      sum_le_sum (fun h _ => (Nat.ceil_lt_add_one (by positivity)).le)
    _ = (∑h∈I,((h:ℝ)/h.totient)^K)+N := by simp [sum_add_distrib,I]
    _ ≤ (B+1)*N := by nlinarith only [hs]
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)
  exact_mod_cast hc

#print axioms mean_singular
end OMA.OmegaRange
