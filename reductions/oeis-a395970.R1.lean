import OMAStatements.S_oeis_a395970

/-!
# Prime squares in the unrestricted lexicographic sequence A395970

A prime square can occur only at the first appearance of the next unused prime.
The multiples of that prime form a clique of size n+1 and consequently all
lie at indices at least n. A prime transposition fixing the earlier terms
excludes both unused smaller primes and earlier larger primes.

The remaining problems concern finite lists of seed labels. H1 realizes such
lists by admissible infinite sequences and determines the first twenty minima.
H2 and H3 ask whether a square candidate has a smaller competing seed.
The seed formulation develops the forest construction in the earlier desk
handoff on A395970, which first exhibited 703 as possible at index 19.
-/

namespace OMA.R_oeis_a395970_R1
open OMA.S_oeis_a395970

theorem shared_prime_square {p u : ℕ} (hp : p.Prime) :
    1 < u.gcd (p^2) ↔ p ∣ u := by
  constructor
  · intro h
    obtain ⟨q,hq,hqg⟩ := Nat.exists_prime_and_dvd (by omega : u.gcd (p^2) ≠ 1)
    have hqp : q ∣ p := hq.dvd_of_dvd_pow (hqg.trans (Nat.gcd_dvd_right _ _))
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp ▸ hqg.trans (Nat.gcd_dvd_left _ _)
  · intro h
    exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos _))
      (Nat.dvd_gcd h (dvd_pow_self _ (by decide))))

theorem prefix_witness {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : a n ≠ 0) :
    ∃ f, Valid f ∧ (∀ i, i < n → f i = a i) ∧ f n = a n := by
  let S : Set ℕ := {v | ∃ f, Valid f ∧ (∀ i, i < n → f i = a i) ∧ f n = v}
  have he : S.Nonempty := by
    by_contra he
    have hz : S = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    have := ha n
    change a n = sInf S at this
    simp_all
  have hm := Nat.sInf_mem he
  rw [← show a n = sInf S from ha n] at hm
  exact hm

theorem square_carrier {f : ℕ → ℕ} (hf : Valid f) {n p : ℕ} (hp : p.Prime)
    (hs : f n = p^2) :
    ({j : ℕ | p ∣ f j} : Set ℕ).encard = (n:ℕ∞)+1 ∧ ∀ i ∈ {j : ℕ | p ∣ f j}, n ≤ i := by
  have hn : n ∈ {j : ℕ | p ∣ f j} := by simp [hs]
  have he : ({j : ℕ | p ∣ f j} : Set ℕ) = insert n ({j : ℕ | j ≠ n ∧ 1 < (f j).gcd (f n)} : Set ℕ) := by
    ext i
    by_cases h : i = n
    · simpa [h] using hn
    · simp [h,hs, shared_prime_square hp]
  have hcard : ({j : ℕ | p ∣ f j} : Set ℕ).encard = (n:ℕ∞)+1 := by
    rw [he,Set.encard_insert_of_notMem (by simp),hf.2 n]
  refine ⟨hcard,?_⟩
  intro i hi
  have hsub : ({j : ℕ | p ∣ f j} : Set ℕ) ⊆ insert i ({j : ℕ | j ≠ i ∧ 1 < (f j).gcd (f i)} : Set ℕ) := by
    intro j hj
    by_cases hji : j = i
    · exact Or.inl hji
    · refine Or.inr ⟨hji,?_⟩
      exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (hf.1 j).1)
        (Nat.dvd_gcd hj hi))
  have hle := Set.encard_le_encard hsub
  rw [hcard,Set.encard_insert_of_notMem (by simp),hf.2 i] at hle
  exact Nat.le_of_succ_le_succ (by exact_mod_cast hle)
theorem prime_swap_principle {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    ∃ r : ℕ → ℕ, (∀ f, Valid f → Valid (fun i => r (f i))) ∧
      (∀ x, x ≠ 0 → ¬ p ∣ x → ¬ q ∣ x → r x = x) ∧
      (∀ x, x ≠ 0 → p ∣ x → ¬ q ∣ x → r x < x) ∧ r (p^2) = q^2 := by
  let relabel (p q x : ℕ) : ℕ :=
    (Finsupp.equivMapDomain (Equiv.swap p q) x.factorization).prod (· ^ ·)

  have swap_prime {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
      (Equiv.swap p q r).Prime := by
    by_cases h : r = p
    · simpa [h] using hq
    by_cases h' : r = q
    · simpa [h'] using hp
    simpa [Equiv.swap_apply_of_ne_of_ne h h'] using hr

  have relabel_support {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) {r : ℕ}
      (hr : r ∈ (Finsupp.equivMapDomain (Equiv.swap p q) x.factorization).support) : r.Prime := by
    rw [Finsupp.mem_support_iff,Finsupp.equivMapDomain_apply,Equiv.symm_swap] at hr
    have h := Nat.prime_of_mem_primeFactors (n := x) (Finsupp.mem_support_iff.mpr hr)
    simpa using swap_prime hp hq h

  have relabel_pos {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (x : ℕ) : 0 < relabel p q x := by
    exact Nat.prod_pow_pos_of_zero_notMem_support fun hm => Nat.not_prime_zero (relabel_support hp hq hm)

  have relabel_factors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (x : ℕ) :
      (relabel p q x).factorization = Finsupp.equivMapDomain (Equiv.swap p q) x.factorization :=
    Nat.prod_pow_factorization_eq_self (fun _ hm => relabel_support hp hq hm)

  have relabel_twice {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hx : x ≠ 0) :
      relabel p q (relabel p q x) = x := by
    apply Nat.factorization_inj (relabel_pos hp hq _).ne' hx
    ext i
    simp [relabel_factors hp hq,Finsupp.equivMapDomain_apply]

  have relabel_prime_power {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (k : ℕ) :
      relabel p q (r^k) = (Equiv.swap p q r)^k := by
    apply Nat.factorization_inj (relabel_pos hp hq _).ne' (pow_ne_zero _ (swap_prime hp hq hr).ne_zero)
    rw [relabel_factors hp hq,hr.factorization_pow,Finsupp.equivMapDomain_single,
      (swap_prime hp hq hr).factorization_pow]

  have relabel_not_prime {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hx : x ≠ 0)
      (hx' : ¬ x.Prime) : ¬ (relabel p q x).Prime := by
    intro h
    have h' := relabel_prime_power hp hq h 1
    simp only [pow_one,relabel_twice hp hq hx] at h'
    exact hx' (h' ▸ swap_prime hp hq h)

  have swap_dvd_relabel {p q r x : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
      (hx : x ≠ 0) : Equiv.swap p q r ∣ relabel p q x ↔ r ∣ x := by
    rw [(swap_prime hp hq hr).dvd_iff_one_le_factorization (relabel_pos hp hq _).ne',
      hr.dvd_iff_one_le_factorization hx,relabel_factors hp hq,Finsupp.equivMapDomain_apply]
    simp

  have relabel_shared {p q x y : ℕ} (hp : p.Prime) (hq : q.Prime) (hx : 0 < x)
      (hy : 0 < y) : 1 < (relabel p q x).gcd (relabel p q y) ↔ 1 < x.gcd y := by
    have conv {u v : ℕ} (hu : 0 < u) : 1 < u.gcd v ↔ ∃ r, r.Prime ∧ r ∣ u ∧ r ∣ v := by
      rw [← Nat.Prime.not_coprime_iff_dvd]
      change 1 < u.gcd v ↔ u.gcd v ≠ 1
      have := Nat.gcd_pos_of_pos_left v hu
      omega
    rw [conv (relabel_pos hp hq _),conv hx]
    constructor
    · rintro ⟨r,hr,h1,h2⟩
      refine ⟨Equiv.swap p q r,swap_prime hp hq hr,?_,?_⟩
      · exact (swap_dvd_relabel hp hq (swap_prime hp hq hr) hx.ne').mp (by simpa using h1)
      · exact (swap_dvd_relabel hp hq (swap_prime hp hq hr) hy.ne').mp (by simpa using h2)
    · rintro ⟨r,hr,h1,h2⟩
      exact ⟨_,swap_prime hp hq hr,(swap_dvd_relabel hp hq hr hx.ne').mpr h1,
        (swap_dvd_relabel hp hq hr hy.ne').mpr h2⟩

  have relabel_valid {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {f : ℕ → ℕ} (hf : Valid f) :
      Valid (fun i => relabel p q (f i)) := by
    refine ⟨fun i => ⟨relabel_pos hp hq _,relabel_not_prime hp hq (hf.1 i).1.ne' (hf.1 i).2⟩,?_⟩
    intro i
    simpa only [relabel_shared hp hq (hf.1 _).1 (hf.1 _).1] using hf.2 i


  have relabel_fixed {p q x : ℕ} (hx : x ≠ 0) (hpx : ¬ p ∣ x) (hqx : ¬ q ∣ x) :
      relabel p q x = x := by
    dsimp only [relabel]
    rw [Finsupp.prod_equivMapDomain]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hx]
    -- Only prime factors of x occur in the product.
    change x.factorization.prod (fun a m => (Equiv.swap p q a)^m) = _
    apply Finset.prod_congr rfl
    intro r hr
    have hd : r ∣ x := Nat.dvd_of_mem_primeFactors hr
    have h1 : r ≠ p := fun e => hpx (e ▸ hd)
    have h2 : r ≠ q := fun e => hqx (e ▸ hd)
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

  have relabel_decreases {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
      (hx : x ≠ 0) (hpx : p ∣ x) (hqx : ¬ q ∣ x) : relabel p q x < x := by
    unfold relabel
    rw [Finsupp.prod_equivMapDomain]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hx]
    apply Finset.prod_lt_prod
    · intro r hr
      exact pow_pos (swap_prime hp hq (Nat.prime_of_mem_primeFactors hr)).pos _
    · intro r hr
      by_cases h : r = p
      · subst r
        simp only [Equiv.swap_apply_left]
        exact Nat.pow_le_pow_left hqp.le _
      · have h' : r ≠ q := fun e => hqx (e ▸ Nat.dvd_of_mem_primeFactors hr)
        simp [Equiv.swap_apply_of_ne_of_ne h h']
    · have hm := Nat.mem_primeFactors.mpr ⟨hp,hpx,hx⟩
      refine ⟨p,hm,?_⟩
      simp only [Equiv.swap_apply_left]
      exact Nat.pow_lt_pow_left hqp (Finsupp.mem_support_iff.mp hm)

  exact ⟨relabel p q,fun _ hf => relabel_valid hp hq hf,
    fun _ hx h1 h2 => relabel_fixed hx h1 h2,
    fun _ hx h1 h2 => relabel_decreases hp hq hqp hx h1 h2,by simpa using relabel_prime_power hp hq hp 2⟩
theorem lex_le {a f : ℕ → ℕ} (ha : IsLexEarliest a) (hf : Valid f) {i : ℕ}
    (hi : ∀ j, j < i → f j = a j) : a i ≤ f i := by
  rw [ha i]
  exact Nat.sInf_le ⟨f,hf,hi,rfl⟩

/-- At a prime square the earlier prime factors are exactly the smaller primes. -/
theorem square_prefix_primes {a : ℕ → ℕ} (ha : IsLexEarliest a) {n p : ℕ} (hp : p.Prime)
    (hs : a n = p^2) : ∀ q, q.Prime → ((∃ i < n, q ∣ a i) ↔ q < p) := by
  obtain ⟨f,hf,hpre,hn⟩ := prefix_witness ha (hs ▸ pow_ne_zero _ hp.ne_zero)
  have hcl := (square_carrier hf hp (hn.trans hs)).2
  have hfresh : ∀ i < n, ¬ p ∣ f i := fun i hi h => (Nat.not_le_of_lt hi) (hcl i h)
  have hsmall : ∀ i < n, ∀ q, q.Prime → q ∣ f i → q < p := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi q hq hd
      by_contra! hle
      have hlt : p < q := lt_of_le_of_ne hle (fun e => hfresh i hi (e.symm ▸ hd))
      obtain ⟨r,hr,hfixed,hdecr,_⟩ := prime_swap_principle hq hp hlt
      have hle' := lex_le ha (hr f hf) (i := i) (fun j hj => by
        have hnq : ¬ q ∣ f j := fun z => (Nat.not_lt_of_ge hle) (ih j hj (hj.trans hi) q hq z)
        exact (hfixed _ (hf.1 j).1.ne' hnq (hfresh j (hj.trans hi))).trans (hpre j (hj.trans hi)))
      rw [← hpre i hi] at hle'
      exact (Nat.not_le_of_lt (hdecr _ (hf.1 i).1.ne' hd (hfresh i hi))) hle'
  intro q hq
  constructor
  · rintro ⟨i,hi,hd⟩
    exact hsmall i hi q hq (hpre i hi ▸ hd)
  · intro hqp
    by_contra! hnone
    obtain ⟨r,hr,hfixed,_,hpow⟩ := prime_swap_principle hp hq hqp
    have hle := lex_le ha (hr f hf) (i := n) (fun j hj => by
      have hnq : ¬ q ∣ f j := hpre j hj ▸ hnone j hj
      exact (hfixed _ (hf.1 j).1.ne' (hfresh j hj) hnq).trans (hpre j hj))
    change a n ≤ r (f n) at hle
    rw [hn,hs,hpow] at hle
    nlinarith

/-- Finite realization of every possible next value and evaluation of the first twenty minima. -/
def H1 : Prop :=
  let C := fun (a : ℕ → ℕ) (n v : ℕ) => ∃ l : List ℕ,
    let b := fun i : ℕ => l[i]?.getD 1
    let d := fun i : ℕ => ((Finset.range (l.length+2)).filter
      (fun j => j ≠ i ∧ 1 < (b j).gcd (b i))).card
    n+1 ≤ l.length ∧ (∀ i : Fin l.length, 0 < b i ∧ ¬ (b i).Prime) ∧
    (∀ i : Fin (n+1), b i = if i.val = n then v else a i) ∧
    (∀ i : Fin l.length, d i ≤ i) ∧ (∀ i : Fin (n+1), d i = i)
  let terms : List ℕ := [1,4,6,15,35,55,91,119,187,209,247,253,299,377,403,527,589,629,697,703]
  ∀ a : ℕ → ℕ, IsLexEarliest a →
    (∀ i < 20, a i = terms[i]?.getD 1) ∧
    (∀ n v, C a n v ↔ ∃ f, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = v)

/-- Augmentation of a finite seed at an index in the next block. -/
def H2 : Prop :=
  let C := fun (a : ℕ → ℕ) (n v : ℕ) => ∃ l : List ℕ,
    let b := fun i : ℕ => l[i]?.getD 1
    let d := fun i : ℕ => ((Finset.range (l.length+2)).filter
      (fun j => j ≠ i ∧ 1 < (b j).gcd (b i))).card
    n+1 ≤ l.length ∧ (∀ i : Fin l.length, 0 < b i ∧ ¬ (b i).Prime) ∧
    (∀ i : Fin (n+1), b i = if i.val = n then v else a i) ∧
    (∀ i : Fin l.length, d i ≤ i) ∧ (∀ i : Fin (n+1), d i = i)
  ∀ n, 20 ≤ n → n < 40 → ∀ (a : ℕ → ℕ) (p : ℕ), p.Prime →
    (∀ i < n, ∀ w < a i, ¬ C a i w) →
    (∀ q, q.Prime → ((∃ i < n, q ∣ a i) ↔ q < p)) →
    C a n (p^2) → ∃ v < p^2, C a n v

/-- Augmentation of finite seeds in the unbounded tail. -/
def H3 : Prop :=
  let C := fun (a : ℕ → ℕ) (n v : ℕ) => ∃ l : List ℕ,
    let b := fun i : ℕ => l[i]?.getD 1
    let d := fun i : ℕ => ((Finset.range (l.length+2)).filter
      (fun j => j ≠ i ∧ 1 < (b j).gcd (b i))).card
    n+1 ≤ l.length ∧ (∀ i : Fin l.length, 0 < b i ∧ ¬ (b i).Prime) ∧
    (∀ i : Fin (n+1), b i = if i.val = n then v else a i) ∧
    (∀ i : Fin l.length, d i ≤ i) ∧ (∀ i : Fin (n+1), d i = i)
  ∀ n, 40 ≤ n → ∀ (a : ℕ → ℕ) (p : ℕ), p.Prime →
    (∀ i < n, ∀ w < a i, ¬ C a i w) →
    (∀ q, q.Prime → ((∃ i < n, q ∣ a i) ↔ q < p)) →
    C a n (p^2) → ∃ v < p^2, C a n v

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a395970.main := by
  intro h1 h2 h3 a ha n hn hs
  obtain ⟨p,hp,hs⟩ := hs
  let C := fun (a : ℕ → ℕ) (n v : ℕ) => ∃ l : List ℕ,
    let b := fun i : ℕ => l[i]?.getD 1
    let d := fun i : ℕ => ((Finset.range (l.length+2)).filter
      (fun j => j ≠ i ∧ 1 < (b j).gcd (b i))).card
    n+1 ≤ l.length ∧ (∀ i : Fin l.length, 0 < b i ∧ ¬ (b i).Prime) ∧
    (∀ i : Fin (n+1), b i = if i.val = n then v else a i) ∧
    (∀ i : Fin l.length, d i ≤ i) ∧ (∀ i : Fin (n+1), d i = i)
  let terms : List ℕ := [1,4,6,15,35,55,91,119,187,209,247,253,299,377,403,527,589,629,697,703]
  obtain ⟨hterms,hcan⟩ := h1 a ha
  change ∀ i < 20, a i = terms[i]?.getD 1 at hterms
  change ∀ i v, C a i v ↔ _ at hcan
  by_cases h : n < 20
  · have hub : ∀ j : Fin 20, terms[j.val]?.getD 1 ≤ 703 := by decide
    have hu := hub ⟨n,h⟩
    change terms[n]?.getD 1 ≤ 703 at hu
    have he := (hterms n h).symm.trans hs
    have hp' : p < 27 := by rw [he] at hu; nlinarith
    have hnonsq : ∀ j : Fin 20, ∀ q : Fin 27, 1 < j.val → terms[j.val]?.getD 1 ≠ q.val^2 := by decide
    exact hnonsq ⟨n,h⟩ ⟨p,hp'⟩ hn he
  · have hm : ∀ i < n, ∀ w < a i, ¬ C a i w := by
      intro i _ w hw hc
      obtain ⟨f,hf,hpre,hv⟩ := (hcan i w).mp hc
      exact hw.not_ge (hv ▸ lex_le ha hf hpre)
    have hc : C a n (p^2) := by
      obtain ⟨f,hf,hpre,hv⟩ := prefix_witness ha (hs ▸ pow_ne_zero _ hp.ne_zero)
      exact (hcan n (p^2)).mpr ⟨f,hf,hpre,hv.trans hs⟩
    have hcomp : ∃ v < p^2, C a n v := by
      by_cases h' : n < 40
      · exact h2 n (by omega) h' a p hp hm (square_prefix_primes ha hp hs) hc
      · exact h3 n (by omega) a p hp hm (square_prefix_primes ha hp hs) hc
    obtain ⟨v,hv,he⟩ := hcomp
    obtain ⟨f,hf,hpre,hx⟩ := (hcan n v).mp he
    have hle := lex_le ha hf hpre
    rw [hs,hx] at hle
    exact hv.not_ge hle

end OMA.R_oeis_a395970_R1
