import OMAStatements.S_mo_309256
import Mathlib

/-! A finite flat polynomial extension has polynomial base whenever some system of ambient
coordinates and some term order have a leading exponent semigroup containing positive pure
powers on all axes and closed under positive-part differences. This file proves the criterion
over any field. H1 and H2 are the complementary obstructions. -/
-- Credit: @vick33
noncomputable section
namespace OMA.R_mo_309256_R1
open MvPolynomial
variable {ι k : Type*} [Field k]
theorem axis_classification (S : AddSubmonoid ((ι →₀ ℕ)))
    (sub : ∀ {a b : (ι →₀ ℕ)}, a ∈ S → b ∈ S → b-a ∈ S)
    (axis : ∀ i : ι, ∃ t : ℕ, 0<t ∧ Finsupp.single i t∈S) :
    ∃ d : ι → ℕ, (∀ i, 0<d i) ∧ ∀ x : (ι →₀ ℕ), x∈S ↔ ∀ i, d i ∣ x i := by
  classical
  let d := fun i=>Nat.find (axis i)
  have dp (i : ι) : 0<d i ∧ Finsupp.single i (d i)∈S := Nat.find_spec (axis i)
  have multiple (i : ι) (m : ℕ) : Finsupp.single i (m*d i)∈S := by
    simpa [←Finsupp.single_smul,smul_eq_mul] using S.nsmul_mem (dp i).2 m
  refine ⟨d,fun i=>(dp i).1,fun x=>⟨?_,?_⟩⟩
  · intro hx i
    let big:=Finsupp.single i (x i*d i)
    have hbig : big∈S:=multiple i _
    have hc:=sub (sub hx hbig) hbig
    have le : x i ≤ x i*d i := Nat.le_mul_of_pos_right _ (dp i).1
    have eq : big-(big-x)=Finsupp.single i (x i) := by
      ext t
      by_cases ht : i=t
      · subst t
        simp only [big,Finsupp.tsub_apply,Finsupp.single_eq_same]
        omega
      · simp [big,Finsupp.tsub_apply,Ne.symm ht]
    rw [eq] at hc
    have hr:=sub (multiple i (x i / d i)) hc
    rw [←Finsupp.single_tsub, Nat.mul_comm (x i / d i), ←Nat.mod_eq_sub_mul_div] at hr
    apply Nat.dvd_of_mod_eq_zero
    by_contra hn
    have least : d i ≤ x i % d i := Nat.find_min' (axis i) ⟨Nat.pos_of_ne_zero hn,hr⟩
    exact (Nat.not_le_of_lt (Nat.mod_lt _ (dp i).1)) least
  · intro divisible
    have hx : x = ∑ i ∈ x.support, Finsupp.single i (x i) := by
      ext i
      simp [Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.sum_ite_eq']
    rw [hx]
    apply S.sum_mem
    intro i hi
    obtain ⟨m,hm⟩:=divisible i
    simpa [hm,Nat.mul_comm] using multiple i m

variable (m : MonomialOrder ι)
theorem kernel_inj_of_distinct_degrees (F : MvPolynomial ι k →ₐ[k] MvPolynomial ι k)
    (J : (ι →₀ ℕ) → (ι →₀ ℕ)) (hJ : Function.Injective J)
    (hd : ∀ x c, c ≠ 0 → F (monomial x c) ≠ 0 ∧ m.degree (F (monomial x c))=J x) :
    Function.Injective F := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  by_contra hn
  have H := MvPolynomial.support_nonempty.mpr hn
  obtain ⟨v,hv,hm⟩:=Finset.exists_max_image p.support (fun x=>m.toSyn (J x)) H
  have hz:=hd v (coeff v p) (mem_support_iff.mp hv)
  have he := congrArg (coeff (J v)) hp
  conv_lhs at he => rw [p.as_sum,map_sum,coeff_sum]
  rw [Finset.sum_eq_single v] at he
  · rw [←hz.2,coeff_zero] at he
    exact (m.coeff_degree_ne_zero_iff.mpr hz.1) he
  · intro j hj ne
    have hu:=hd j (coeff j p) (mem_support_iff.mp hj)
    exact m.coeff_eq_zero_of_lt (by
      rw [hu.2]
      exact lt_of_le_of_ne (hm _ hj) (fun q=>ne (hJ (m.toSyn.injective q))))
  · exact fun abs => (abs hv).elim

theorem leading_degrees_give_range (F : MvPolynomial ι k →ₐ[k] MvPolynomial ι k)
    (A : Subalgebra k (MvPolynomial ι k)) (hFA : F.range≤A)
    (matchTerm : ∀ p : A, p.val ≠ 0 → ∃ q, m.degree (F q)=m.degree p.val ∧
        m.leadingCoeff (F q)=m.leadingCoeff p.val) :
    F.range=A := by
  classical
  refine le_antisymm hFA ?_
  intro f hf
  let P (v : m.syn) := ∀ p : A, m.toSyn (m.degree p.val)=v → p.val∈F.range
  have ind (v : m.syn) : P v := by
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      intro p hp
      by_cases h0 : m.degree p.val=0
      · obtain ⟨c,hc⟩ : ∃ c : k, p.val=C c := by
          exact ⟨_,m.degree_eq_zero_iff.mp h0⟩
        rw [hc]
        exact F.range.algebraMap_mem c
      have pn : p.val ≠ 0:=m.ne_zero_of_degree_ne_zero h0
      obtain ⟨q,hq,hl⟩:=matchTerm p pn
      have qR : F q∈F.range:=⟨q,rfl⟩
      let rest : A:=⟨p.val-F q,A.sub_mem p.property (hFA qR)⟩
      have hle : m.toSyn (m.degree rest.val) ≤ m.toSyn (m.degree p.val) := by
        change m.toSyn (m.degree (p.val-F q)) ≤ _
        exact m.degree_sub_le.trans (sup_le le_rfl (by rw [hq]))
      have lt : m.toSyn (m.degree rest.val) < v := by
        rw [←hp]
        apply lt_of_le_of_ne hle
        intro e
        have hdeg := m.toSyn.injective e
        have rn:=m.ne_zero_of_degree_ne_zero (show m.degree rest.val≠0 by rwa [hdeg])
        have bad:=m.coeff_degree_ne_zero_iff.mpr rn
        rw [hdeg] at bad
        apply bad
        change coeff (m.degree p.val) (p.val-F q)=0
        rw [coeff_sub,sub_eq_zero]
        simpa [MonomialOrder.leadingCoeff,hq] using hl.symm
      have hr:=ih _ lt rest rfl
      have sum:=F.range.add_mem hr qR
      change p.val-F q+F q ∈ F.range at sum
      simpa using sum
  exact ind _ ⟨f,hf⟩ rfl

variable [Finite ι]
theorem eval_scaled_degree (d : ι → ℕ) (g : ι → MvPolynomial ι k)
    (hg : ∀ i, g i≠0) (hd : ∀ i, m.degree (g i)=Finsupp.single i (d i))
    (x : (ι →₀ ℕ)) (c : k) (hc:c≠0) :
    aeval g (monomial x c) ≠ 0 ∧ m.degree (aeval g (monomial x c))=(Finsupp.equivFunOnFinite.symm fun i => d i*x i) := by
  classical
  rw [aeval_monomial]
  have Cne : (algebraMap k (MvPolynomial ι k)) c ≠ 0 := by simpa using hc
  have Pne := Finset.prod_ne_zero_iff.mpr (fun i (_ : i∈x.support)=>pow_ne_zero (x i) (hg i))
  refine ⟨mul_ne_zero Cne Pne,?_⟩
  simp only [Finsupp.prod] 
  rw [m.degree_mul Cne Pne]
  change m.degree (C c)+m.degree (∏ i ∈ x.support, g i^x i)=_
  rw [m.degree_C,zero_add,m.degree_prod (fun i _=>pow_ne_zero _ (hg i))]
  simp only [m.degree_pow,hd]
  ext i
  simp [Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.sum_ite_eq',Nat.mul_comm,mul_ite]
  exact Or.inr

theorem rectangular_initial_is_polynomial (A : Subalgebra k (MvPolynomial ι k)) :
    let T : Set (ι →₀ ℕ) := {u | ∃ f : A, f.val≠0 ∧ m.degree f.val=u}
    (∀ {u v : ι →₀ ℕ}, u∈T → v∈T → v-u∈T) →
    (∀ i:ι, ∃ t:ℕ, 0<t ∧ Finsupp.single i t∈T) →
    Nonempty (A ≃ₐ[k] MvPolynomial ι k) := by
  classical
  intro T sub axis
  let S : AddSubmonoid (ι →₀ ℕ) := {
    carrier := T
    zero_mem' := ⟨1,one_ne_zero,m.degree_one⟩
    add_mem' := by
      rintro a b ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
      exact ⟨f*g,mul_ne_zero hf hg,m.degree_mul hf hg⟩ }
  obtain ⟨d,pos,classify⟩:=axis_classification S sub axis
  have singleMem (i : ι) : Finsupp.single i (d i)∈S := by
    apply (classify _).mpr
    intro j
    by_cases h : i=j
    · subst j; simp
    · simp [Ne.symm h]
  choose g ng deg using singleMem
  let f : ι → MvPolynomial ι k := fun i=>(g i).val
  let F : MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=aeval f
  have evaldeg := eval_scaled_degree m d f ng deg
  let scale (x : ι →₀ ℕ) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i=>d i*x i)
  have injD : Function.Injective scale := by
    intro x y he
    ext i
    exact Nat.eq_of_mul_eq_mul_left (pos i) (congrArg (fun z : (ι →₀ ℕ)=>z i) he)
  have inj : Function.Injective F:=kernel_inj_of_distinct_degrees m F _ injD evaldeg
  have inside : F.range≤A := by
    rintro z ⟨p,rfl⟩
    induction p using MvPolynomial.induction_on with
    | C c => simpa [F] using A.algebraMap_mem c
    | add a b ha hb => simpa [map_add] using A.add_mem ha hb
    | mul_X p i hp => simpa [F,map_mul] using A.mul_mem hp (g i).property
  have rangeEq:=leading_degrees_give_range m F A inside (by
    intro p pn
    have divs:=(classify (m.degree p.val)).mp ⟨p,pn,rfl⟩
    let x:(ι →₀ ℕ):=Finsupp.equivFunOnFinite.symm (fun i=>m.degree p.val i/d i)
    have sx : scale x=m.degree p.val := by ext i;exact Nat.mul_div_cancel' (divs i)
    let q : MvPolynomial ι k:=monomial x 1
    have qq:=evaldeg x 1 one_ne_zero
    have lc : m.leadingCoeff (F q)≠0:=m.leadingCoeff_ne_zero_iff.mpr qq.1
    let c:=m.leadingCoeff p.val / m.leadingCoeff (F q)
    have cn : c≠0:=div_ne_zero (m.leadingCoeff_ne_zero_iff.mpr pn) lc
    refine ⟨C c*q,?_,?_⟩
    · have hC : F (C c)=C c := F.commutes c
      rw [map_mul,hC,m.degree_mul (by simpa using cn : (C c : MvPolynomial ι k)≠0) qq.1,m.degree_C,zero_add]
      exact qq.2.trans sx
    · change m.leadingCoeff (aeval f (C c*q))=_
      rw [map_mul,aeval_C,m.leadingCoeff_mul]
      change m.leadingCoeff (C c)*m.leadingCoeff (F q)=_
      simp [c,lc])
  exact ⟨(A.equivOfEq _ rangeEq.symm).trans (AlgEquiv.ofInjective F inj).symm⟩
/-- No coordinate presentation supplies initial pure powers on all axes. -/
def H1 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ)
    (A : Subalgebra k (MvPolynomial (Fin n) k)), Module.Finite A (MvPolynomial (Fin n) k) →
    Module.Flat A (MvPolynomial (Fin n) k) →
    let E (e : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k) (m : MonomialOrder.{0,0} (Fin n)) :
      Set (Fin n →₀ ℕ) := {u | ∃ f : A.map e.toAlgHom, f.val≠0 ∧ m.degree f.val=u}
    let Ax (e) (m) := ∀ i:Fin n, ∃ t:ℕ, 0<t ∧ Finsupp.single i t∈E e m
    (¬∃ e m, Ax e m) → ∃ t : ℕ, Nonempty (A ≃ₐ[k] MvPolynomial (Fin t) k)

/-- All presentations supplying pure powers have an obstructing pair of leading exponents. -/
def H2 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ)
    (A : Subalgebra k (MvPolynomial (Fin n) k)), Module.Finite A (MvPolynomial (Fin n) k) →
    Module.Flat A (MvPolynomial (Fin n) k) →
    let E (e : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k) (m : MonomialOrder.{0,0} (Fin n)) :
      Set (Fin n →₀ ℕ) := {u | ∃ f : A.map e.toAlgHom, f.val≠0 ∧ m.degree f.val=u}
    let Ax (e) (m) := ∀ i:Fin n, ∃ t:ℕ, 0<t ∧ Finsupp.single i t∈E e m
    (∃ e m, Ax e m) → (∀ e m, Ax e m → ∃ a∈E e m, ∃ b∈E e m, b-a∉E e m) →
    ∃ t : ℕ, Nonempty (A ≃ₐ[k] MvPolynomial (Fin t) k)

theorem main : H1 → H2 → type_of% @OMA.S_mo_309256.main := by
  classical
  intro h1 h2 k _ _ _ n A hF hL
  let E (e : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k) (m : MonomialOrder.{0,0} (Fin n)) :
      Set (Fin n →₀ ℕ) := {u | ∃ f : A.map e.toAlgHom, f.val≠0 ∧ m.degree f.val=u}
  let Ax (e) (m) := ∀ i:Fin n, ∃ t:ℕ, 0<t ∧ Finsupp.single i t∈E e m
  by_cases ha : ∃ e m, Ax e m
  · by_cases solved : ∃ t : ℕ, Nonempty (A ≃ₐ[k] MvPolynomial (Fin t) k)
    · exact solved
    apply h2 k n A hF hL ha
    intro e m ax
    by_contra no
    push Not at no
    obtain ⟨eqv⟩:=rectangular_initial_is_polynomial m (A.map e.toAlgHom) (fun {a b} hA hB=>no a hA b hB) ax
    exact solved ⟨n,⟨(e.subalgebraMap A).trans eqv⟩⟩
  · exact h1 k n A hF hL ha
end OMA.R_mo_309256_R1

