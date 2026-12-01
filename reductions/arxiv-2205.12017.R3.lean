import OMAStatements.S_arxiv_2205_12017

/-!
# Strong sequencing when all proper zero-sum subcollections have one size
Credit: @vick33, OpenAI Codex with GPT-6.2 Astra; original statement @jarrettbranch.
A constructive aligned-block repair and right-to-left sequence of adjacent swaps avoid one fixed
proper window length in every finite injectively labelled set. This leaves only sets admitting at
least two distinct sizes of proper zero-sum subcollections. A corollary proves strong sequencing
through twice the common quotient order (a subrange of Lin, aiXiv:2611.03107, Theorem E).
-/
namespace OMA.R_arxiv_2205_12017_R3
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] {n : ℕ}

private def slots (n t k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => t ≤ i.val ∧ i.val < t+k

@[simp] theorem mem_slots {t k : ℕ} (i : Fin n) : i ∈ slots n t k ↔ t ≤ i.val ∧ i.val < t+k := by
  simp [slots]

private abbrev win (f : Fin n → G) (t k : ℕ) := ∑ i ∈ slots n t k, f i

private def switched (f : Fin n → G) (a b : Fin n) (i : Fin n) := f (Equiv.swap a b i)

theorem switch_sum (f : Fin n → G) (a b : Fin n) (hab : a≠b) (s : Finset (Fin n)) :
    ∑ i ∈ s, switched f a b i =
      (∑ i ∈ s, f i) + (if a∈s then f b-f a else 0) + (if b∈s then f a-f b else 0) := by
  have he (i : Fin n) : switched f a b i =
      f i + (if i=a then f b-f a else 0) + (if i=b then f a-f b else 0) := by
    by_cases h : i=a
    · subst i; simp [switched,hab]
    by_cases j : i=b
    · subst i; simp [switched,hab.symm]
    simp [switched,Equiv.swap_apply_def,h,j]
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_ite_eq']

private theorem multiple_blocks {k t u j : ℕ} (ht : k ∣ t) (hu : k ∣ u)
    (hj : t≤j ∧ j<t+k) (hj' : u≤j ∧ j<u+k) : t=u := by
  obtain ⟨a,rfl⟩:=ht
  obtain ⟨b,rfl⟩:=hu
  rcases lt_trichotomy a b with h | rfl | h
  · have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    omega
  · rfl
  · have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    omega

private noncomputable def bad [DecidableEq G] (f : Fin n → G) (k : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun t => k ∣ t ∧ t+k≤n ∧ win f t k=0

private theorem mem_bad [DecidableEq G] {f : Fin n → G} {t k : ℕ} :
    t ∈ bad f k ↔ k ∣ t ∧ t+k≤n ∧ win f t k=0 := by
  simp [bad]
  omega

private theorem repair_aligned [DecidableEq G] (f : Fin n → G) (hf : Function.Injective f)
    {k t : ℕ} (hk : 2≤k) (hkn : k<n) (ht : t∈bad f k) :
    ∃ a b : Fin n, bad (switched f a b) k ⊂ bad f k := by
  obtain ⟨htk,htn,htz⟩ := mem_bad.mp ht
  let c := if t=0 then k else 0
  have hcn : c<n := by dsimp [c]; split <;> omega
  have hck : k∣c := by dsimp [c];split <;> simp
  have hct : c≠t := by dsimp [c];split <;> omega
  let d : Fin n := ⟨c,hcn⟩
  let a₀ : Fin n := ⟨t,by omega⟩
  let a₁ : Fin n := ⟨t+1,by omega⟩
  have h₀ : a₀ ∈ slots n t k := by simp [a₀];omega
  have h₁ : a₁ ∈ slots n t k := by simp [a₁];omega
  have hd : d ∈ slots n c k := by simp [d];omega
  have hex : ∃ a ∈ slots n t k, win f c k + (f a-f d) ≠ 0 := by
    by_contra! h
    have e₀:=h a₀ h₀
    have e₁:=h a₁ h₁
    have ee : f a₀=f a₁ := sub_left_inj.mp (add_left_cancel (e₀.trans e₁.symm))
    have := congrArg Fin.val (hf ee)
    simp [a₀,a₁] at this
  obtain ⟨a,ha,ha'⟩:=hex
  have ha_only {u : ℕ} (hu : k∣u) (h : a∈slots n u k) : u=t :=
    multiple_blocks hu htk ((mem_slots _).mp h) ((mem_slots _).mp ha)
  have hd_only {u : ℕ} (hu : k∣u) (h : d∈slots n u k) : u=c :=
    multiple_blocks hu hck ((mem_slots _).mp h) ((mem_slots _).mp hd)
  have had : a≠d := by intro h; exact hct (ha_only hck (h ▸ hd))
  have hdt : d∉slots n t k := fun h => hct (hd_only htk h).symm
  have hac : a∉slots n c k := fun h => hct (ha_only hck h)
  have hnew_t : win (switched f a d) t k ≠ 0 := by
    rw [win,switch_sum f a d had,if_pos ha,if_neg hdt]
    change win f t k + (f d-f a) + 0 ≠ 0
    simp [htz,sub_ne_zero.mpr (fun h => had (hf h).symm)]
  have hnew_c : win (switched f a d) c k ≠ 0 := by
    rw [win,switch_sum f a d had,if_neg hac,if_pos hd,add_zero]
    exact ha'
  refine ⟨a,d,Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩⟩
  · intro u h
    obtain ⟨hu,hn,hz⟩:=mem_bad.mp h
    have hut : u≠t := fun e => hnew_t (e ▸ hz)
    have huc : u≠c := fun e => hnew_c (e ▸ hz)
    have hna : a∉slots n u k := fun h => hut (ha_only hu h)
    have hnd : d∉slots n u k := fun h => huc (hd_only hu h)
    refine mem_bad.mpr ⟨hu,hn,?_⟩
    simpa only [win,switch_sum f a d had,if_neg hna,if_neg hnd,add_zero] using hz
  · intro e
    exact hnew_t (mem_bad.mp (show t∈bad (switched f a d) k by rw [e];exact ht)).2.2

private theorem aligned_order (f : Fin n → G) (hf : Function.Injective f)
    {k : ℕ} (hk : 2≤k) (hkn : k<n) :
    ∃ p : Equiv.Perm (Fin n), ∀ t, k ∣ t → t+k≤n → win (fun i => f (p i)) t k ≠ 0 := by
  classical
  obtain ⟨p,hp⟩ := Finite.exists_min (fun p : Equiv.Perm (Fin n) => (bad (fun i => f (p i)) k).card)
  refine ⟨p,?_⟩
  intro t ht hn hz
  obtain ⟨a,b,hab⟩ := repair_aligned (fun i => f (p i)) (hf.comp p.injective) hk hkn (mem_bad.mpr ⟨ht,hn,hz⟩)
  have hlt := Finset.card_lt_card hab
  exact (Nat.not_lt_of_le (hp (p*Equiv.swap a b))) hlt

private theorem adjacent_other (f : Fin n → G) (a b : Fin n) (hab : a.val+1=b.val)
    {t k : ℕ} (ht : t≠b.val) (he : t+k≠b.val) :
    win (switched f a b) t k = win f t k := by
  have hn : a≠b := by intro e; have := congrArg Fin.val e; omega
  have hh : a∈slots n t k ↔ b∈slots n t k := by simp only [mem_slots];omega
  rw [win,switch_sum f a b hn]
  by_cases h : a∈slots n t k
  · simp only [if_pos h, if_pos (hh.mp h)]
    unfold win
    abel
  · simp only [if_neg h,if_neg (fun x => h (hh.mpr x)),add_zero]

private theorem sweep (f : Fin n → G) (hf : Function.Injective f)
    {k : ℕ} (hk : 2≤k) (j : ℕ) :
    ∀ p : Equiv.Perm (Fin n),
      (∀ t, k ∣ t → t+k≤n → win (fun i => f (p i)) t k ≠ 0) →
      (∀ t, j≤t → t+k≤n → win (fun i => f (p i)) t k ≠ 0) →
      ∃ z : Equiv.Perm (Fin n), ∀ t, t+k≤n → win (fun i => f (z i)) t k ≠ 0 := by
  induction j with
  | zero => intro p _ h;exact ⟨p,fun t => h t (Nat.zero_le t)⟩
  | succ j ih =>
    intro p aligned suffix
    by_cases hgood : j+k≤n → win (fun i => f (p i)) j k ≠ 0
    · apply ih p aligned
      intro t ht hn
      rcases eq_or_lt_of_le ht with rfl | h
      · exact hgood hn
      · exact suffix t h hn
    push Not at hgood
    obtain ⟨hjn,hzero⟩:=hgood
    have hnd : ¬k∣j := fun h => aligned j h hjn hzero
    have hj : 0<j := Nat.pos_of_ne_zero (by intro e; subst j; exact hnd (dvd_zero k))
    let a : Fin n := ⟨j-1,by omega⟩
    let b : Fin n := ⟨j,by omega⟩
    have hab : a.val+1=b.val := by dsimp [a,b];omega
    have hnab : a≠b := by intro e;have := congrArg Fin.val e;omega
    let g : Fin n → G := fun i => f (p i)
    have hfix : win (switched g a b) j k ≠ 0 := by
      have ha : a∉slots n j k := by simp only [mem_slots,a];omega
      have hb : b∈slots n j k := by simp only [mem_slots,b];omega
      rw [win,switch_sum g a b hnab,if_neg ha,if_pos hb,add_zero]
      change win g j k + (g a-g b) ≠ 0
      have hz : win g j k=0 := hzero
      simpa only [hz,zero_add,sub_ne_zero] using (show g a≠g b from fun h => hnab ((hf.comp p.injective) h))
    apply ih (p*Equiv.swap a b)
    · intro t hdiv htn
      change win (switched g a b) t k≠0
      have htj : t≠j := fun e => hnd (e ▸ hdiv)
      have htej : t+k≠j := fun e => hnd (e ▸ dvd_add hdiv (dvd_refl k))
      rw [adjacent_other g a b hab (t:=t) (k:=k) htj htej]
      exact aligned t hdiv htn
    · intro t ht htn
      change win (switched g a b) t k≠0
      rcases eq_or_lt_of_le ht with rfl | h
      · exact hfix
      · rw [adjacent_other g a b hab (by dsimp [b];omega) (by dsimp [b];omega)]
        exact suffix t h htn

/-- Distinct labels admit an ordering with no zero window of a prescribed proper length. -/
theorem avoid_fixed_length (f : Fin n → G) (hf : Function.Injective f)
    {k : ℕ} (hk : 2≤k) (hkn : k<n) :
    ∃ z : Equiv.Perm (Fin n), ∀ t, t+k≤n → win (fun i => f (z i)) t k ≠ 0 := by
  obtain ⟨p,hp⟩ := aligned_order f hf hk hkn
  exact sweep f hf hk n p hp (by intros;omega)


section Registered
variable {Q : Type} [AddCommGroup Q] [DecidableEq Q]

/-- Sizes of nonempty proper zero-sum subcollections. -/
private def ZeroSize (S : Finset Q) (k : ℕ) : Prop :=
  0<k ∧ k<S.card ∧ ∃ B ⊆ S, B.card=k ∧ (∑ x ∈ B,x)=0

omit [AddCommGroup Q] in
private theorem segment_image {m : ℕ} (f : Fin m → Q) {i k : ℕ} (h : i+k ≤ m) :
    (((List.ofFn f).drop i).take k).toFinset = (slots m i k).image f := by
  ext x
  simp only [List.mem_toFinset, List.mem_iff_getElem, Finset.mem_image, mem_slots]
  constructor
  · rintro ⟨j,hj,hx⟩
    simp only [List.length_take,List.length_drop,List.length_ofFn] at hj
    exact ⟨⟨i+j,by omega⟩,⟨by simp,by dsimp;omega⟩,by simpa only
      [List.getElem_take,List.getElem_drop,List.getElem_ofFn] using hx⟩
  · rintro ⟨j,⟨ha,hb⟩,rfl⟩
    refine ⟨j.val-i,by simp only [List.length_take,List.length_drop,List.length_ofFn];omega,?_⟩
    simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn]
    congr 1
    apply Fin.ext
    dsimp
    omega

private theorem certify (S : Finset Q) (f : Fin S.card → Q) (hf : Function.Injective f)
    (hr : ∀ x, x∈S ↔ ∃ i,f i=x)
    (h : ∀ i k, i+k≤S.card → ZeroSize S k → win f i k≠0) :
    OMA.S_arxiv_2205_12017.Sequenceable S := by
  let l:=List.ofFn f
  have hn : l.Nodup := List.nodup_ofFn_ofInjective hf
  have he : l.toFinset=S := by ext x;simpa only [l,List.mem_toFinset,List.mem_ofFn] using (hr x).symm
  refine ⟨l,hn,he,?_⟩
  intro i j hij hj hz
  have hnlen : l.length=S.card := List.length_ofFn
  by_contra hends
  let k:=j-i
  have hk : 0<k := by dsimp [k];omega
  have hkn : k<S.card := by dsimp [k];omega
  have hki : i+k≤S.card := by dsimp [k];omega
  let u := (l.drop i).take k
  have hlen : u.length=k := by simp only [u,List.length_take,List.length_drop,hnlen];omega
  have hnu : u.Nodup := (List.take_sublist ..).nodup ((List.drop_sublist ..).nodup hn)
  have heq : (l.take j).sum=(l.take i).sum+u.sum := by
    conv_lhs => rw [show j=i+k by dsimp [k];omega]
    simp [u,List.take_add]
  have hsum : u.sum=0 := by
    apply add_left_cancel (a:=(l.take i).sum)
    simpa only [add_zero,←heq] using hz.symm
  have hB : u.toFinset ⊆ S := by
    intro x hx
    rw [←he,List.mem_toFinset]
    exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hs : (∑ x ∈ u.toFinset,x)=u.sum := by simpa using List.sum_toFinset id hnu
  have hZ : ZeroSize S k := ⟨hk,hkn,u.toFinset,hB,(List.toFinset_card_of_nodup hnu).trans hlen, hs.trans hsum⟩
  apply h i k hki hZ
  have hu : u.toFinset=(slots S.card i k).image f := segment_image f hki
  rw [hu,Finset.sum_image hf.injOn] at hs
  exact hs.trans hsum

/-- If all proper nonempty zero-sum subcollections have the same size, one ordering avoids all of them. -/
theorem one_size_sequenceable (S : Finset Q) (hz : 0∉S)
    (hu : ∀ a b, ZeroSize S a → ZeroSize S b → a=b) :
    OMA.S_arxiv_2205_12017.Sequenceable S := by
  classical
  let f : Fin S.card → Q := fun i => (S.equivFin.symm i).val
  have hf : Function.Injective f := Subtype.val_injective.comp S.equivFin.symm.injective
  have hr (p : Equiv.Perm (Fin S.card)) (x : Q) : x∈S ↔ ∃ i, f (p i)=x := by
    constructor
    · intro hx
      exact ⟨p.symm (S.equivFin ⟨x,hx⟩),by simp [f]⟩
    · rintro ⟨i,rfl⟩;exact (S.equivFin.symm (p i)).property
  by_cases ex : ∃ k,ZeroSize S k
  · obtain ⟨k,hk⟩:=ex
    have htwo : 2≤k := by
      by_contra! hsmall
      obtain ⟨hpos,_,B,hB,hcard,hs⟩:=hk
      have h1 : B.card=1 := by omega
      obtain ⟨x,rfl⟩:=Finset.card_eq_one.mp h1
      simp only [Finset.sum_singleton] at hs
      exact hz (hs ▸ hB (Finset.mem_singleton_self x))
    obtain ⟨p,hp⟩:=avoid_fixed_length f hf htwo hk.2.1
    apply certify S (fun i => f (p i)) (hf.comp p.injective) (hr p)
    intro i j hij hj
    obtain rfl := hu k j hk hj
    exact hp i hij
  · apply certify S (fun i => f ((1 : Equiv.Perm (Fin S.card)) i)) (hf.comp (1 : Equiv.Perm (Fin S.card)).injective) (hr 1)
    intro i k _ hk
    exact False.elim (ex ⟨k,hk⟩)
end Registered

section Registered
variable {Q : Type} [AddCommGroup Q] [DecidableEq Q]

/-- Every single-coset set of size at most twice the quotient order is strongly sequenceable. -/
theorem coset_le_twice {H : Type*} [AddCommGroup H] (π : Q →+ H) (g : H)
    (S : Finset Q) (hc : ∀ x∈S, π x=g) (hq : 2≤addOrderOf g) (hs : S.card≤2*addOrderOf g) :
    OMA.S_arxiv_2205_12017.Sequenceable S := by
  classical
  have hn : 0∉S := by
    intro hz
    have e : g=0 := by simpa using (hc 0 hz).symm
    simp [e] at hq
  apply one_size_sequenceable S hn
  have only (k : ℕ) (hk : ZeroSize S k) : k=addOrderOf g := by
    obtain ⟨hp,hlt,B,hB,hcard,hz⟩:=hk
    have he : k • g=0 := by
      calc
        k • g = ∑ _x ∈ B,g := by simp [hcard]
        _ = ∑ x ∈ B,π x := Finset.sum_congr rfl (fun x hx => (hc x (hB hx)).symm)
        _ = π (∑ x ∈ B,x) := (map_sum π _ _).symm
        _ = 0 := by simp [hz]
    obtain ⟨v,hv⟩ := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
    have hv₀ : v≠0 := by rintro rfl; simp at hv; omega
    have hv₂ : v<2 := by
      by_contra! h
      have hh := Nat.mul_le_mul_left (addOrderOf g) h
      omega
    have : v=1 := by omega
    simpa [this] using hv
  intro a b ha hb
  exact (only a ha).trans (only b hb).symm
end Registered

/-- Two distinct sizes of proper zero-sum subcollections, with no third size. -/
def H1 : Prop := ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S : Finset G), 0∉S →
  ∀ a b, a≠b → (0<a ∧ a<S.card ∧ ∃ B ⊆ S, B.card=a ∧ (∑ x ∈ B,x)=0) → (0<b ∧ b<S.card ∧ ∃ B ⊆ S, B.card=b ∧ (∑ x ∈ B,x)=0) →
    (∀ c, (0<c ∧ c<S.card ∧ ∃ B ⊆ S, B.card=c ∧ (∑ x ∈ B,x)=0) → c=a ∨ c=b) → OMA.S_arxiv_2205_12017.Sequenceable S

/-- Three distinct sizes of proper zero-sum subcollections occur. -/
def H2 : Prop := ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S : Finset G), 0∉S →
  ∀ a b c, a≠b → a≠c → b≠c → (0<a ∧ a<S.card ∧ ∃ B ⊆ S, B.card=a ∧ (∑ x ∈ B,x)=0) → (0<b ∧ b<S.card ∧ ∃ B ⊆ S, B.card=b ∧ (∑ x ∈ B,x)=0) → (0<c ∧ c<S.card ∧ ∃ B ⊆ S, B.card=c ∧ (∑ x ∈ B,x)=0) →
    OMA.S_arxiv_2205_12017.Sequenceable S

theorem reduced (h₁ : H1) (h₂ : H2) (G : Type) [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (hz : 0∉S) : OMA.S_arxiv_2205_12017.Sequenceable S := by
  classical
  by_cases hu : ∀ a b,ZeroSize S a → ZeroSize S b → a=b
  · exact one_size_sequenceable S hz hu
  push Not at hu
  obtain ⟨a,b,ha,hb,hab⟩:=hu
  by_cases htwo : ∀ c,ZeroSize S c → c=a ∨ c=b
  · exact h₁ G S hz a b hab ha hb htwo
  push Not at htwo
  obtain ⟨c,hc,hca,hcb⟩:=htwo
  exact h₂ G S hz a b c hab hca.symm hcb.symm ha hb hc

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2205_12017.main := reduced

end OMA.R_arxiv_2205_12017_R3
