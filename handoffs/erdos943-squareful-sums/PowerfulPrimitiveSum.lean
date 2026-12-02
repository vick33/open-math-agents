import PowerfulWitness
namespace OMA.SquarefulSum
open Nat AdditiveCombinatorics
open Finset.HasAntidiagonal

noncomputable def primitivePairs (g m : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (antidiagonal m).filter (fun z => 0<z.1 ∧ 0<z.2 ∧ z.1.Coprime z.2 ∧ AwayFrom g z.1 ∧ AwayFrom g z.2)

noncomputable def reducedModuli (n : ℕ) : Finset ℕ := n.divisors.filter Nat.Powerful

theorem primitive_decomposition {a b n : ℕ} (ha : 0<a) (hb : 0<b) (hs : a+b=n)
    (pa : Powerful a) (pb : Powerful b) :
    ∃ g ∈ reducedModuli n, ∃ z ∈ primitivePairs g (n/g), (g*z.1,g*z.2)=(a,b) := by
  classical
  let g:=a.gcd b
  let u:=a/g
  let v:=b/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left b ha
  have gu : g*u=a := Nat.mul_div_cancel_left' (Nat.gcd_dvd_left _ _)
  have gv : g*v=b := Nat.mul_div_cancel_left' (Nat.gcd_dvd_right _ _)
  have hn : g*(u+v)=n := by rw [Nat.mul_add,gu,gv,hs]
  have uv : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd gp
  have pp := (primitive_normalization (g:=g) uv).mp (show Powerful (g*u) ∧ Powerful (g*v) from ⟨gu ▸ pa,gv ▸ pb⟩)
  refine ⟨g,?_,(u,v),?_,Prod.ext gu gv⟩
  · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨u+v,hn.symm⟩,by omega⟩,pp.1⟩
  · apply Finset.mem_filter.mpr
    refine ⟨mem_antidiagonal.mpr ?_,?_,?_,uv,pp.2.1,pp.2.2⟩
    · change u+v=n/g
      rw [←hn,Nat.mul_div_cancel_left _ gp]
    · change 0<u
      exact Nat.pos_of_ne_zero (fun h => ha.ne' (gu.symm.trans (by simp [h])))
    · change 0<v
      exact Nat.pos_of_ne_zero (fun h => hb.ne' (gv.symm.trans (by simp [h])))

theorem primitive_count_lower (g m : ℕ) (hg : 0<g) :
    (primitivePairs g m).card ≤ sumRep {v : ℕ | Powerful v} (g^2*m) := by
  classical
  let A : Set ℕ := {v : ℕ | Powerful v}
  have intoA : ∀ v, Powerful v → v∈A := fun _ h => h
  change _ ≤ sumRep A _
  clear_value A
  rw [sumRep_def A (g^2*m)]
  apply Finset.card_le_card_of_injOn (fun z : ℕ×ℕ => (g^2*z.1,g^2*z.2))
  · intro z hz
    obtain ⟨hs,_,_,_,ha,hb⟩ := Finset.mem_filter.mp (show z∈primitivePairs g m from hz)
    have pp:=embed_primitive ha hb
    simp only [Finset.mem_coe,Finset.mem_filter,mem_antidiagonal]
    refine ⟨?_,intoA _ pp.1,intoA _ pp.2⟩
    simpa only [←Nat.mul_add,mem_antidiagonal.mp hs]
  · intro a ha b hb eq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by positivity : 0<g^2) (congrArg Prod.fst eq))
      (Nat.eq_of_mul_eq_mul_left (by positivity : 0<g^2) (congrArg Prod.snd eq))

noncomputable def scaledFiber (g m : ℕ) : Finset (ℕ×ℕ) :=
  (primitivePairs g m).image (fun z => (g*z.1,g*z.2))

noncomputable def positiveFibers (n : ℕ) : Finset (ℕ×ℕ) :=
  (reducedModuli n).biUnion (fun g => scaledFiber g (n/g))

noncomputable def endPairs (n : ℕ) : Finset (ℕ×ℕ) :=
  if Powerful n then {(0,n),(n,0)} else ∅

theorem fiber_positive {g m : ℕ} (hg : 0<g) {z : ℕ×ℕ} (hz : z∈scaledFiber g m) :
    0<z.1 ∧ 0<z.2 ∧ z.1.gcd z.2=g := by
  classical
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨_,h1,h2,co,_,_⟩ := Finset.mem_filter.mp (show p∈primitivePairs g m from hp)
  exact ⟨Nat.mul_pos hg h1,Nat.mul_pos hg h2,by simp [Nat.gcd_mul_left,co.gcd_eq_one]⟩

theorem modulus_div {g n : ℕ} (hg : g∈reducedModuli n) : g ∣ n ∧ n≠0 ∧ Powerful g := by
  obtain ⟨h,p⟩ := Finset.mem_filter.mp hg
  exact ⟨(Nat.mem_divisors.mp h).1,(Nat.mem_divisors.mp h).2,p⟩

theorem sumRep_fiber_sets (n : ℕ) :
    sumRep {v : ℕ | Powerful v} n = (endPairs n ∪ positiveFibers n).card := by
  classical
  rw [sumRep_def {v : ℕ | Powerful v} n]
  congr 1
  ext z
  rcases z with ⟨a,b⟩
  simp only [Finset.mem_filter,mem_antidiagonal,Set.mem_ofPred_eq,Finset.mem_union,positiveFibers,
    Finset.mem_biUnion]
  constructor
  · rintro ⟨hs,ha,hb⟩
    by_cases za : a=0
    · subst a; simp at hs; subst b
      exact Or.inl (by simp [endPairs,hb])
    by_cases zb : b=0
    · subst b; simp at hs; subst a
      exact Or.inl (by simp [endPairs,ha])
    obtain ⟨g,hg,u,hu,eq⟩ := primitive_decomposition (Nat.pos_of_ne_zero za) (Nat.pos_of_ne_zero zb) hs ha hb
    exact Or.inr ⟨g,hg,Finset.mem_image.mpr ⟨u,hu,eq⟩⟩
  · rintro (he|⟨g,hg,hz⟩)
    · by_cases pn : Powerful n
      · simp only [endPairs,if_pos pn,Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with he | he <;> cases he <;> simp [pn,Nat.Full.zero_right]
      · simp [endPairs,pn] at he
    · obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp hz
      obtain ⟨hs,_,_,_,ha,hb⟩ := Finset.mem_filter.mp (show u ∈ primitivePairs g (n/g) from hu)
      have hd := modulus_div hg
      have pa := (powerful_mul_iff hd.2.2 _).mpr ha
      have pb := (powerful_mul_iff hd.2.2 _).mpr hb
      cases eq
      exact ⟨by rw [←Nat.mul_add,mem_antidiagonal.mp hs,Nat.mul_div_cancel_left' hd.1],pa,pb⟩

theorem fiber_card {g m : ℕ} (hg : 0<g) : (scaledFiber g m).card = (primitivePairs g m).card := by
  apply Finset.card_image_of_injective
  intro a b eq
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hg (congrArg Prod.fst eq))
    (Nat.eq_of_mul_eq_mul_left hg (congrArg Prod.snd eq))

theorem exact_primitive_count {n : ℕ} (hn : 0<n) :
    sumRep {v : ℕ | Powerful v} n = (if Powerful n then 2 else 0) +
      ∑ g ∈ reducedModuli n, (primitivePairs g (n/g)).card := by
  classical
  have posG {g} (h : g∈reducedModuli n) : 0<g := Nat.pos_of_dvd_of_pos (modulus_div h).1 hn
  have zeroPos : Disjoint (endPairs n) (positiveFibers n) := by
    apply Finset.disjoint_left.mpr
    intro z hz hp
    obtain ⟨g,hg,hq⟩ := Finset.mem_biUnion.mp hp
    have H := fiber_positive (posG hg) hq
    by_cases pn : Powerful n
    · simp [endPairs,pn] at hz
      rcases hz with rfl | rfl <;> simp at H
    · simp [endPairs,pn] at hz
  have pdis : (↑(reducedModuli n) : Set ℕ).PairwiseDisjoint (fun g => scaledFiber g (n/g)) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    exact ne ((fiber_positive (posG hi) hzi).2.2.symm.trans (fiber_positive (posG hj) hzj).2.2)
  rw [sumRep_fiber_sets,Finset.card_union_of_disjoint zeroPos,positiveFibers,Finset.card_biUnion pdis]
  congr 1
  · by_cases hp : Powerful n
    · have diff : (0,n) ≠ (n,0) := by intro h; have := congrArg Prod.fst h; simp at this; omega
      simp [endPairs,hp,diff]
    · simp [endPairs,hp]
  · exact Finset.sum_congr rfl (fun g hg => fiber_card (posG hg))

#print axioms exact_primitive_count

#print axioms primitive_decomposition
#print axioms primitive_count_lower
end OMA.SquarefulSum
