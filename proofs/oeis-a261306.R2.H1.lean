import OMAReductions.R_oeis_a261306_R2

/-!
# Certifying the first thirty-one prime outputs of the Cloître countdown

Credit: @vick33, with the original statement by @jarrettbranch.
A186258 publishes these output values, due to Benoît Cloître and M. F. Hasler.
This proof establishes that these are all zeros through index 30481537933547265742098792.
It advances across 396 nonunit gcd events. Short skipped intervals are checked
directly. Long intervals use a complete factorization and Hasler's remainder
test. Each large primality fact has a self-contained Pratt certificate, using
the Mathlib Lucas theorem and repeated modular squaring.

The increasing zero indices define a canonical output sequence. The shifted
outputs divided by successive powers of seven form an antitone sequence,
so the normalized unshifted outputs converge to a nonnegative real number.
Its upper bound from the 31st output rules out the numerical estimate
1.15917467758687... in A186258. Positivity of the limit remains open.
-/
namespace OMA.CloitreGrowth
open OMA.S_oeis_a261306
open Filter Topology

/-- A positive countdown always descends by at least one, so a zero lies
at distance at most the current sequence value. -/
theorem reaches_zero (n x : ℕ) (hn : 0<n) (hx : a n=x) :
    ∃ d≤x, a (n+d)=0 := by
  induction x using Nat.strong_induction_on generalizing n with
  | h x ih =>
    by_cases zero : x=0
    · exact ⟨0,Nat.zero_le _,by simpa only [Nat.add_zero,zero] using hx⟩
    · have hp : 0<x := by omega
      let g := Nat.gcd x (6*n+5)
      have gp : 0<g := Nat.gcd_pos_of_pos_left _ hp
      have e : a (n+1)=x-g := OMA.R_oeis_a261306_R2.step_positive hn hx hp
      obtain ⟨d,hd,hz⟩ := ih (x-g) (by omega) (n+1) (by omega) e
      exact ⟨d+1,by omega,by simpa only [show n+(d+1)=(n+1)+d by omega] using hz⟩

private theorem later_exists (n : ℕ) : ∃ j, n<j ∧ a j=0 := by
  obtain ⟨d,_,hd⟩ := reaches_zero (n+1) (a (n+1)) (by omega) rfl
  exact ⟨(n+1)+d,by omega,hd⟩

noncomputable def nextZero (n : ℕ) : ℕ := open Classical in Nat.find (later_exists n)

theorem next_spec (n : ℕ) : n < nextZero n ∧ a (nextZero n)=0 := by
  classical
  exact Nat.find_spec (later_exists n)

theorem next_le (n : ℕ) {j : ℕ} (hj : n<j) (hz : a j=0) : nextZero n ≤ j := by
  classical
  exact Nat.find_min' (later_exists n) ⟨hj,hz⟩

theorem next_eq (n j : ℕ) (hlt : n<j) (hz : a j=0)
    (positive : ∀ i, n < i → i < j → 0 < a i) : nextZero n = j := by
  have up := next_le n hlt hz
  obtain ⟨lo,hzero⟩ := next_spec n
  by_contra neq
  have := positive (nextZero n) lo (by omega)
  omega

/-- The first zero is at 2; successive values enumerate all later zeros in order. -/
noncomputable def zeroIndex : ℕ → ℕ
  | 0 => 2
  | k+1 => nextZero (zeroIndex k)

theorem zeroIndex_zero (k : ℕ) : a (zeroIndex k)=0 := by
  cases k with
  | zero => decide +kernel
  | succ k => exact (next_spec (zeroIndex k)).2

theorem zeroIndex_pos (k : ℕ) : 0 < zeroIndex k := by
  cases k with
  | zero => decide
  | succ k => exact Nat.zero_lt_of_lt (next_spec (zeroIndex k)).1

theorem next_boundary (n : ℕ) (hn : 0<n) (hz : a n=0) : nextZero n ≤ 7*n+6 := by
  have e := OMA.R_oeis_a261306_R2.step_zero hn hz
  obtain ⟨d,hd,halt⟩ := reaches_zero (n+1) (6*n+5) (by omega) e
  have ne := next_le n (j:=(n+1)+d) (by omega) halt
  omega

/-- output 0 is 17, the first (one-based) term of A186258. -/
noncomputable def output (k : ℕ) : ℕ := 6*zeroIndex k+5

theorem output_growth (k : ℕ) : output (k+1)+1 ≤ 7*(output k+1) := by
  have h := next_boundary (zeroIndex k) (zeroIndex_pos k) (zeroIndex_zero k)
  change 6*nextZero (zeroIndex k)+5+1 ≤ 7*(6*zeroIndex k+5+1)
  omega

noncomputable def upper (k : ℕ) : ℝ := ((output k : ℝ)+1) / 7^(k+1)

theorem upper_antitone : Antitone upper := by
  apply antitone_nat_of_succ_le
  intro k
  have hg : (output (k+1) : ℝ)+1 ≤ 7*((output k : ℝ)+1) := by
    exact_mod_cast output_growth k
  have hk : (0:ℝ)<7^(k+1) := by positivity
  unfold upper
  calc
    _ ≤ (7*((output k : ℝ)+1))/(7^(k+1)*7) := by
      rw [pow_succ (7:ℝ) (k+1)]
      exact (div_le_div_iff_of_pos_right (by positivity)).mpr hg
    _ = _ := by field_simp

noncomputable def growthLimit : ℝ := ⨅ k, upper k

theorem upper_nonneg (k : ℕ) : 0 ≤ upper k := by unfold upper; positivity

theorem limit_le (k : ℕ) : growthLimit ≤ upper k := by
  apply ciInf_le
  exact ⟨0,fun _ ⟨j,hj⟩ => hj ▸ upper_nonneg j⟩

theorem limit_nonneg : 0 ≤ growthLimit := le_ciInf upper_nonneg

theorem upper_converges : Tendsto upper atTop (𝓝 growthLimit) := by
  apply tendsto_atTop_ciInf upper_antitone
  exact ⟨0,fun _ ⟨j,hj⟩ => hj ▸ upper_nonneg j⟩

/-- The normalized outputs always converge; the open positive-growth issue is
whether this limit vanishes. -/
theorem output_converges :
    Tendsto (fun k : ℕ => (output k : ℝ)/7^(k+1)) atTop (𝓝 growthLimit) := by
  have small : Tendsto (fun k : ℕ => (1:ℝ)/7^(k+1)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/7)
      (by norm_num : (1:ℝ)/7<1)
    have h' := h.mul_const (1/7:ℝ)
    simpa [div_pow,pow_succ,one_div,mul_comm] using h'
  have h := upper_converges.sub small
  simpa only [sub_zero] using h.congr (fun k => by unfold upper; rw [←sub_div];ring)

end OMA.CloitreGrowth

namespace OMA.CloitreFinite
open OMA.S_oeis_a261306

private def binPower {p : ℕ} (a : ZMod p) : ℕ → ℕ → ZMod p
  | 0, _ => 1
  | fuel+1, e =>
    let r := binPower a fuel (e/2)
    if e%2=0 then r*r else r*r*a

private theorem binPower_correct {p : ℕ} (a : ZMod p) (fuel e : ℕ) (he : e<2^fuel) :
    binPower a fuel e = a^e := by
  induction fuel generalizing e with
  | zero =>
    have : e=0 := by simpa using he
    simp [this,binPower]
  | succ k ih =>
    have hh : e/2<2^k := by rw [pow_succ] at he;omega
    simp only [binPower,ih _ hh]
    by_cases h : e%2=0
    · simp only [h,if_true]
      calc _ = a^(e/2+e/2) := (pow_add _ _ _).symm
           _ = _ := congrArg (a ^ ·) (by omega)
    · simp only [h,if_false]
      calc _ = a^(e/2+e/2+1) := by rw [pow_succ,pow_add]
           _ = _ := congrArg (a ^ ·) (by omega)

private theorem factor_member {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hf : ∀ p∈fs, Nat.Prime p) (hd : q ∣ fs.prod) : q∈fs := by
  induction fs with
  | nil => exact False.elim (hq.not_dvd_one hd)
  | cons p tail ih =>
    rcases hq.dvd_mul.mp hd with left | right
    · have hp := hf p (by simp)
      rcases (Nat.dvd_prime hp).mp left with h | h
      · exact False.elim (hq.ne_one h)
      · simp [h]
    · exact List.mem_cons_of_mem _ (ih (fun t ht => hf t (List.mem_cons_of_mem _ ht)) right)

/-- A Pratt certificate with a verified factorization of p−1 and fast modular powers. -/
private theorem pratt (p a fuel : ℕ) (fs : List ℕ) (hf : ∀ q∈fs, Nat.Prime q)
    (hprod : fs.prod=p-1) (hsize : p-1<2^fuel)
    (h1 : binPower (a : ZMod p) fuel (p-1)=1)
    (ht : fs.all (fun q => decide (binPower (a : ZMod p) fuel ((p-1)/q) ≠ 1)) = true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · simpa only [binPower_correct _ _ _ hsize] using h1
  · intro q hq hd
    have mem := factor_member hq fs hf (hprod ▸ hd)
    have h := of_decide_eq_true (List.all_eq_true.mp ht q mem)
    have hs := (Nat.div_le_self (p-1) q).trans_lt hsize
    simpa only [binPower_correct _ _ _ hs] using h
open OMA.CloitreGrowth

private def Node (n x ordinal : ℕ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → k < n → a k=0 → (6*k+5).Prime) ∧ a n=x ∧
  zeroIndex ordinal < n ∧
  ∀ j, zeroIndex ordinal < j → j < n → 0 < a j

private def GoodZero (z ordinal : ℕ) : Prop :=
  a z=0 ∧ (∀ k : ℕ, 1 ≤ k → k ≤ z → a k=0 → (6*k+5).Prime) ∧ zeroIndex ordinal=z

private theorem initial : GoodZero 2 0 := by
  refine ⟨by decide,?_,rfl⟩
  intro k hk hk' hz
  interval_cases k
  · have one : a 1=1 := by decide
    omega
  · decide

private theorem restart {z ord : ℕ} (h : GoodZero z ord) (hz : 0<z) :
    Node (z+1) (6*z+5) ord := by
  refine ⟨fun k hk hkn hzero => h.2.1 k hk (by omega) hzero,
    OMA.R_oeis_a261306_R2.step_zero hz h.1,by rw [h.2.2];omega,?_⟩
  intro j hj hj'
  rw [h.2.2] at hj
  omega

private theorem move (n x m d g : ℕ) {ord : ℕ} (h : Node n x ord) (hn : 0<n)
    (hm : m=6*(n+x)+5) (hd : d<x) (hg : g=Nat.gcd (x-d) m)
    (hu : ∀ j<d, (x-j).Coprime m) : Node (n+d+1) (x-d-g) ord := by
  obtain ⟨step,_,positive⟩ := OMA.R_oeis_a261306_R2.event hn h.2.1 hm hd hu hg
  have pos (j : ℕ) (lo : n ≤ j) (hi : j < n+d+1) : 0 < a j := by
    have result := positive (j-n) (by omega)
    simpa only [show n+(j-n)=j by omega] using result
  refine ⟨?_,step,by have := h.2.2.1; omega,?_⟩
  · intro j hj hlt hz
    by_cases old : j<n
    · exact h.1 j hj old hz
    · have hp := pos j (by omega) hlt
      omega
  · intro j hj hlt
    by_cases old : j<n
    · exact h.2.2.2 j hj old
    · exact pos j (by omega) hlt

private theorem finish (n x m : ℕ) {ord : ℕ} (h : Node n x ord) (hn : 0<n)
    (hm : m=6*(n+x)+5) (hp : m.Prime) : GoodZero (n+x) (ord+1) := by
  obtain ⟨hzero,positive,_⟩ := OMA.R_oeis_a261306_R2.terminal_prime hn h.2.1 hm hp
  have pos (j : ℕ) (lo : n ≤ j) (hi : j < n+x) : 0 < a j := by
    have result := positive (j-n) (by omega)
    simpa only [show n+(j-n)=j by omega] using result
  refine ⟨hzero,?_,?_⟩
  · intro k hk hlt hz
    by_cases endpt : k=n+x
    · simpa only [endpt,←hm] using hp
    · by_cases old : k<n
      · exact h.1 k hk old hz
      · have := pos k (by omega) (by omega)
        omega
  · change nextZero (zeroIndex ord) = n+x
    apply next_eq _ _ (by have := h.2.2.1; omega) hzero
    intro j hj hlt
    by_cases old : j<n
    · exact h.2.2.2 j hj old
    · exact pos j (by omega) hlt

private theorem small_skip (x m d : ℕ)
    (h : (List.range d).all (fun j => decide ((x-j).gcd m=1)) = true) :
    ∀ j<d, (x-j).Coprime m := by
  intro j hj
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))

private theorem factor_skip (x m d : ℕ) (fs : List ℕ) (hd : d≤x) (hm : fs.prod=m)
    (hf : ∀ p∈fs, Nat.Prime p) (hr : fs.all (fun p => decide (d≤x%p)) = true) :
    ∀ j<d, (x-j).Coprime m := by
  apply OMA.R_oeis_a261306_R2.units_of_residues hd
  intro p hp hdiv
  have mem := factor_member hp fs hf (hm ▸ hdiv)
  exact of_decide_eq_true (List.all_eq_true.mp hr p mem)


private theorem empty_primes : ∀ q∈([] : List ℕ), Nat.Prime q := by simp
private theorem cons_primes {p : ℕ} {ps : List ℕ} (hp : p.Prime)
    (hs : ∀ q∈ps, Nat.Prime q) : ∀ q∈p::ps, Nat.Prime q := by
  intro q h
  rcases List.mem_cons.mp h with eq | tail
  · exact eq ▸ hp
  · exact hs q tail

private def proved211 : {q : ℕ // q.Prime} :=
  ⟨211, pratt 211 2 8 [2,3,5,7]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved223 : {q : ℕ // q.Prime} :=
  ⟨223, pratt 223 3 8 [2,3,37]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved227 : {q : ℕ // q.Prime} :=
  ⟨227, pratt 227 2 8 [2,113]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved229 : {q : ℕ // q.Prime} :=
  ⟨229, pratt 229 6 8 [2,2,3,19]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved233 : {q : ℕ // q.Prime} :=
  ⟨233, pratt 233 3 8 [2,2,2,29]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved239 : {q : ℕ // q.Prime} :=
  ⟨239, pratt 239 7 8 [2,7,17]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved241 : {q : ℕ // q.Prime} :=
  ⟨241, pratt 241 7 8 [2,2,2,2,3,5]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved251 : {q : ℕ // q.Prime} :=
  ⟨251, pratt 251 6 8 [2,5,5,5]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved257 : {q : ℕ // q.Prime} :=
  ⟨257, pratt 257 3 9 [2,2,2,2,2,2,2,2]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved263 : {q : ℕ // q.Prime} :=
  ⟨263, pratt 263 5 9 [2,131]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved269 : {q : ℕ // q.Prime} :=
  ⟨269, pratt 269 2 9 [2,2,67]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved271 : {q : ℕ // q.Prime} :=
  ⟨271, pratt 271 6 9 [2,3,3,3,5]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved277 : {q : ℕ // q.Prime} :=
  ⟨277, pratt 277 5 9 [2,2,3,23]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved281 : {q : ℕ // q.Prime} :=
  ⟨281, pratt 281 3 9 [2,2,2,5,7]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved283 : {q : ℕ // q.Prime} :=
  ⟨283, pratt 283 3 9 [2,3,47]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved293 : {q : ℕ // q.Prime} :=
  ⟨293, pratt 293 2 9 [2,2,73]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved307 : {q : ℕ // q.Prime} :=
  ⟨307, pratt 307 5 9 [2,3,3,17]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved311 : {q : ℕ // q.Prime} :=
  ⟨311, pratt 311 17 9 [2,5,31]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved313 : {q : ℕ // q.Prime} :=
  ⟨313, pratt 313 10 9 [2,2,2,3,13]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved317 : {q : ℕ // q.Prime} :=
  ⟨317, pratt 317 2 9 [2,2,79]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved331 : {q : ℕ // q.Prime} :=
  ⟨331, pratt 331 3 9 [2,3,5,11]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved337 : {q : ℕ // q.Prime} :=
  ⟨337, pratt 337 10 9 [2,2,2,2,3,7]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved347 : {q : ℕ // q.Prime} :=
  ⟨347, pratt 347 2 9 [2,173]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved349 : {q : ℕ // q.Prime} :=
  ⟨349, pratt 349 2 9 [2,2,3,29]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved353 : {q : ℕ // q.Prime} :=
  ⟨353, pratt 353 3 9 [2,2,2,2,2,11]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved359 : {q : ℕ // q.Prime} :=
  ⟨359, pratt 359 7 9 [2,179]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved367 : {q : ℕ // q.Prime} :=
  ⟨367, pratt 367 6 9 [2,3,61]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved373 : {q : ℕ // q.Prime} :=
  ⟨373, pratt 373 2 9 [2,2,3,31]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved379 : {q : ℕ // q.Prime} :=
  ⟨379, pratt 379 2 9 [2,3,3,3,7]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved383 : {q : ℕ // q.Prime} :=
  ⟨383, pratt 383 5 9 [2,191]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved389 : {q : ℕ // q.Prime} :=
  ⟨389, pratt 389 2 9 [2,2,97]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved397 : {q : ℕ // q.Prime} :=
  ⟨397, pratt 397 5 9 [2,2,3,3,11]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved401 : {q : ℕ // q.Prime} :=
  ⟨401, pratt 401 3 9 [2,2,2,2,5,5]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved409 : {q : ℕ // q.Prime} :=
  ⟨409, pratt 409 21 9 [2,2,2,3,17]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved419 : {q : ℕ // q.Prime} :=
  ⟨419, pratt 419 2 9 [2,11,19]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved421 : {q : ℕ // q.Prime} :=
  ⟨421, pratt 421 2 9 [2,2,3,5,7]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved431 : {q : ℕ // q.Prime} :=
  ⟨431, pratt 431 7 9 [2,5,43]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved433 : {q : ℕ // q.Prime} :=
  ⟨433, pratt 433 5 9 [2,2,2,2,3,3,3]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved439 : {q : ℕ // q.Prime} :=
  ⟨439, pratt 439 15 9 [2,3,73]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved443 : {q : ℕ // q.Prime} :=
  ⟨443, pratt 443 2 9 [2,13,17]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved449 : {q : ℕ // q.Prime} :=
  ⟨449, pratt 449 3 9 [2,2,2,2,2,2,7]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved457 : {q : ℕ // q.Prime} :=
  ⟨457, pratt 457 13 9 [2,2,2,3,19]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved461 : {q : ℕ // q.Prime} :=
  ⟨461, pratt 461 2 9 [2,2,5,23]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved463 : {q : ℕ // q.Prime} :=
  ⟨463, pratt 463 3 9 [2,3,7,11]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved467 : {q : ℕ // q.Prime} :=
  ⟨467, pratt 467 2 9 [2,233]
    (cons_primes (by decide +kernel) (cons_primes (proved233.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved479 : {q : ℕ // q.Prime} :=
  ⟨479, pratt 479 13 9 [2,239]
    (cons_primes (by decide +kernel) (cons_primes (proved239.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved487 : {q : ℕ // q.Prime} :=
  ⟨487, pratt 487 3 9 [2,3,3,3,3,3]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved491 : {q : ℕ // q.Prime} :=
  ⟨491, pratt 491 2 9 [2,5,7,7]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved499 : {q : ℕ // q.Prime} :=
  ⟨499, pratt 499 7 9 [2,3,83]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved503 : {q : ℕ // q.Prime} :=
  ⟨503, pratt 503 5 9 [2,251]
    (cons_primes (by decide +kernel) (cons_primes (proved251.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved509 : {q : ℕ // q.Prime} :=
  ⟨509, pratt 509 2 9 [2,2,127]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved521 : {q : ℕ // q.Prime} :=
  ⟨521, pratt 521 3 10 [2,2,2,5,13]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved541 : {q : ℕ // q.Prime} :=
  ⟨541, pratt 541 2 10 [2,2,3,3,3,5]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved557 : {q : ℕ // q.Prime} :=
  ⟨557, pratt 557 2 10 [2,2,139]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved569 : {q : ℕ // q.Prime} :=
  ⟨569, pratt 569 3 10 [2,2,2,71]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved571 : {q : ℕ // q.Prime} :=
  ⟨571, pratt 571 3 10 [2,3,5,19]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved577 : {q : ℕ // q.Prime} :=
  ⟨577, pratt 577 5 10 [2,2,2,2,2,2,3,3]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved587 : {q : ℕ // q.Prime} :=
  ⟨587, pratt 587 2 10 [2,293]
    (cons_primes (by decide +kernel) (cons_primes (proved293.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved599 : {q : ℕ // q.Prime} :=
  ⟨599, pratt 599 7 10 [2,13,23]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved601 : {q : ℕ // q.Prime} :=
  ⟨601, pratt 601 7 10 [2,2,2,3,5,5]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved607 : {q : ℕ // q.Prime} :=
  ⟨607, pratt 607 3 10 [2,3,101]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved613 : {q : ℕ // q.Prime} :=
  ⟨613, pratt 613 2 10 [2,2,3,3,17]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved617 : {q : ℕ // q.Prime} :=
  ⟨617, pratt 617 3 10 [2,2,2,7,11]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved631 : {q : ℕ // q.Prime} :=
  ⟨631, pratt 631 3 10 [2,3,3,5,7]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved643 : {q : ℕ // q.Prime} :=
  ⟨643, pratt 643 11 10 [2,3,107]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved647 : {q : ℕ // q.Prime} :=
  ⟨647, pratt 647 5 10 [2,17,19]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved653 : {q : ℕ // q.Prime} :=
  ⟨653, pratt 653 2 10 [2,2,163]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved659 : {q : ℕ // q.Prime} :=
  ⟨659, pratt 659 2 10 [2,7,47]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved661 : {q : ℕ // q.Prime} :=
  ⟨661, pratt 661 2 10 [2,2,3,5,11]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved677 : {q : ℕ // q.Prime} :=
  ⟨677, pratt 677 2 10 [2,2,13,13]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved683 : {q : ℕ // q.Prime} :=
  ⟨683, pratt 683 5 10 [2,11,31]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved691 : {q : ℕ // q.Prime} :=
  ⟨691, pratt 691 3 10 [2,3,5,23]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved709 : {q : ℕ // q.Prime} :=
  ⟨709, pratt 709 2 10 [2,2,3,59]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved719 : {q : ℕ // q.Prime} :=
  ⟨719, pratt 719 11 10 [2,359]
    (cons_primes (by decide +kernel) (cons_primes (proved359.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved727 : {q : ℕ // q.Prime} :=
  ⟨727, pratt 727 5 10 [2,3,11,11]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved733 : {q : ℕ // q.Prime} :=
  ⟨733, pratt 733 6 10 [2,2,3,61]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved739 : {q : ℕ // q.Prime} :=
  ⟨739, pratt 739 3 10 [2,3,3,41]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved743 : {q : ℕ // q.Prime} :=
  ⟨743, pratt 743 5 10 [2,7,53]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved751 : {q : ℕ // q.Prime} :=
  ⟨751, pratt 751 3 10 [2,3,5,5,5]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved757 : {q : ℕ // q.Prime} :=
  ⟨757, pratt 757 2 10 [2,2,3,3,3,7]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved761 : {q : ℕ // q.Prime} :=
  ⟨761, pratt 761 6 10 [2,2,2,5,19]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved773 : {q : ℕ // q.Prime} :=
  ⟨773, pratt 773 2 10 [2,2,193]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved787 : {q : ℕ // q.Prime} :=
  ⟨787, pratt 787 2 10 [2,3,131]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved809 : {q : ℕ // q.Prime} :=
  ⟨809, pratt 809 3 10 [2,2,2,101]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved821 : {q : ℕ // q.Prime} :=
  ⟨821, pratt 821 2 10 [2,2,5,41]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved827 : {q : ℕ // q.Prime} :=
  ⟨827, pratt 827 2 10 [2,7,59]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved829 : {q : ℕ // q.Prime} :=
  ⟨829, pratt 829 2 10 [2,2,3,3,23]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved839 : {q : ℕ // q.Prime} :=
  ⟨839, pratt 839 11 10 [2,419]
    (cons_primes (by decide +kernel) (cons_primes (proved419.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved857 : {q : ℕ // q.Prime} :=
  ⟨857, pratt 857 3 10 [2,2,2,107]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved859 : {q : ℕ // q.Prime} :=
  ⟨859, pratt 859 2 10 [2,3,11,13]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved877 : {q : ℕ // q.Prime} :=
  ⟨877, pratt 877 2 10 [2,2,3,73]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved887 : {q : ℕ // q.Prime} :=
  ⟨887, pratt 887 5 10 [2,443]
    (cons_primes (by decide +kernel) (cons_primes (proved443.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved907 : {q : ℕ // q.Prime} :=
  ⟨907, pratt 907 2 10 [2,3,151]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved911 : {q : ℕ // q.Prime} :=
  ⟨911, pratt 911 17 10 [2,5,7,13]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved919 : {q : ℕ // q.Prime} :=
  ⟨919, pratt 919 7 10 [2,3,3,3,17]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved929 : {q : ℕ // q.Prime} :=
  ⟨929, pratt 929 3 10 [2,2,2,2,2,29]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved941 : {q : ℕ // q.Prime} :=
  ⟨941, pratt 941 2 10 [2,2,5,47]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved953 : {q : ℕ // q.Prime} :=
  ⟨953, pratt 953 3 10 [2,2,2,7,17]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved967 : {q : ℕ // q.Prime} :=
  ⟨967, pratt 967 5 10 [2,3,7,23]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved971 : {q : ℕ // q.Prime} :=
  ⟨971, pratt 971 6 10 [2,5,97]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved983 : {q : ℕ // q.Prime} :=
  ⟨983, pratt 983 5 10 [2,491]
    (cons_primes (by decide +kernel) (cons_primes (proved491.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved991 : {q : ℕ // q.Prime} :=
  ⟨991, pratt 991 6 10 [2,3,3,5,11]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1009 : {q : ℕ // q.Prime} :=
  ⟨1009, pratt 1009 11 10 [2,2,2,2,3,3,7]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1013 : {q : ℕ // q.Prime} :=
  ⟨1013, pratt 1013 3 10 [2,2,11,23]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1031 : {q : ℕ // q.Prime} :=
  ⟨1031, pratt 1031 14 11 [2,5,103]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1049 : {q : ℕ // q.Prime} :=
  ⟨1049, pratt 1049 3 11 [2,2,2,131]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1061 : {q : ℕ // q.Prime} :=
  ⟨1061, pratt 1061 2 11 [2,2,5,53]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1063 : {q : ℕ // q.Prime} :=
  ⟨1063, pratt 1063 3 11 [2,3,3,59]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1091 : {q : ℕ // q.Prime} :=
  ⟨1091, pratt 1091 2 11 [2,5,109]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1109 : {q : ℕ // q.Prime} :=
  ⟨1109, pratt 1109 2 11 [2,2,277]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved277.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1153 : {q : ℕ // q.Prime} :=
  ⟨1153, pratt 1153 5 11 [2,2,2,2,2,2,2,3,3]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1163 : {q : ℕ // q.Prime} :=
  ⟨1163, pratt 1163 5 11 [2,7,83]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1181 : {q : ℕ // q.Prime} :=
  ⟨1181, pratt 1181 7 11 [2,2,5,59]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1193 : {q : ℕ // q.Prime} :=
  ⟨1193, pratt 1193 3 11 [2,2,2,149]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1201 : {q : ℕ // q.Prime} :=
  ⟨1201, pratt 1201 11 11 [2,2,2,2,3,5,5]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1217 : {q : ℕ // q.Prime} :=
  ⟨1217, pratt 1217 3 11 [2,2,2,2,2,2,19]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1223 : {q : ℕ // q.Prime} :=
  ⟨1223, pratt 1223 5 11 [2,13,47]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1231 : {q : ℕ // q.Prime} :=
  ⟨1231, pratt 1231 3 11 [2,3,5,41]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1237 : {q : ℕ // q.Prime} :=
  ⟨1237, pratt 1237 2 11 [2,2,3,103]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1249 : {q : ℕ // q.Prime} :=
  ⟨1249, pratt 1249 7 11 [2,2,2,2,2,3,13]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1259 : {q : ℕ // q.Prime} :=
  ⟨1259, pratt 1259 2 11 [2,17,37]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1277 : {q : ℕ // q.Prime} :=
  ⟨1277, pratt 1277 2 11 [2,2,11,29]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1279 : {q : ℕ // q.Prime} :=
  ⟨1279, pratt 1279 3 11 [2,3,3,71]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1291 : {q : ℕ // q.Prime} :=
  ⟨1291, pratt 1291 2 11 [2,3,5,43]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1297 : {q : ℕ // q.Prime} :=
  ⟨1297, pratt 1297 10 11 [2,2,2,2,3,3,3,3]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1301 : {q : ℕ // q.Prime} :=
  ⟨1301, pratt 1301 2 11 [2,2,5,5,13]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1319 : {q : ℕ // q.Prime} :=
  ⟨1319, pratt 1319 13 11 [2,659]
    (cons_primes (by decide +kernel) (cons_primes (proved659.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1321 : {q : ℕ // q.Prime} :=
  ⟨1321, pratt 1321 13 11 [2,2,2,3,5,11]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1327 : {q : ℕ // q.Prime} :=
  ⟨1327, pratt 1327 3 11 [2,3,13,17]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1361 : {q : ℕ // q.Prime} :=
  ⟨1361, pratt 1361 3 11 [2,2,2,2,5,17]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1373 : {q : ℕ // q.Prime} :=
  ⟨1373, pratt 1373 2 11 [2,2,7,7,7]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1423 : {q : ℕ // q.Prime} :=
  ⟨1423, pratt 1423 3 11 [2,3,3,79]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1433 : {q : ℕ // q.Prime} :=
  ⟨1433, pratt 1433 3 11 [2,2,2,179]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1439 : {q : ℕ // q.Prime} :=
  ⟨1439, pratt 1439 7 11 [2,719]
    (cons_primes (by decide +kernel) (cons_primes (proved719.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1451 : {q : ℕ // q.Prime} :=
  ⟨1451, pratt 1451 2 11 [2,5,5,29]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1471 : {q : ℕ // q.Prime} :=
  ⟨1471, pratt 1471 6 11 [2,3,5,7,7]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1481 : {q : ℕ // q.Prime} :=
  ⟨1481, pratt 1481 3 11 [2,2,2,5,37]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1483 : {q : ℕ // q.Prime} :=
  ⟨1483, pratt 1483 2 11 [2,3,13,19]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1489 : {q : ℕ // q.Prime} :=
  ⟨1489, pratt 1489 14 11 [2,2,2,2,3,31]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1543 : {q : ℕ // q.Prime} :=
  ⟨1543, pratt 1543 5 11 [2,3,257]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved257.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1553 : {q : ℕ // q.Prime} :=
  ⟨1553, pratt 1553 3 11 [2,2,2,2,97]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1567 : {q : ℕ // q.Prime} :=
  ⟨1567, pratt 1567 3 11 [2,3,3,3,29]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1571 : {q : ℕ // q.Prime} :=
  ⟨1571, pratt 1571 2 11 [2,5,157]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1579 : {q : ℕ // q.Prime} :=
  ⟨1579, pratt 1579 3 11 [2,3,263]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved263.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1597 : {q : ℕ // q.Prime} :=
  ⟨1597, pratt 1597 11 11 [2,2,3,7,19]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1601 : {q : ℕ // q.Prime} :=
  ⟨1601, pratt 1601 3 11 [2,2,2,2,2,2,5,5]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1609 : {q : ℕ // q.Prime} :=
  ⟨1609, pratt 1609 7 11 [2,2,2,3,67]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1613 : {q : ℕ // q.Prime} :=
  ⟨1613, pratt 1613 3 11 [2,2,13,31]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1619 : {q : ℕ // q.Prime} :=
  ⟨1619, pratt 1619 2 11 [2,809]
    (cons_primes (by decide +kernel) (cons_primes (proved809.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1699 : {q : ℕ // q.Prime} :=
  ⟨1699, pratt 1699 3 11 [2,3,283]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved283.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1721 : {q : ℕ // q.Prime} :=
  ⟨1721, pratt 1721 3 11 [2,2,2,5,43]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1723 : {q : ℕ // q.Prime} :=
  ⟨1723, pratt 1723 3 11 [2,3,7,41]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1789 : {q : ℕ // q.Prime} :=
  ⟨1789, pratt 1789 6 11 [2,2,3,149]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1811 : {q : ℕ // q.Prime} :=
  ⟨1811, pratt 1811 6 11 [2,5,181]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1871 : {q : ℕ // q.Prime} :=
  ⟨1871, pratt 1871 14 11 [2,5,11,17]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1873 : {q : ℕ // q.Prime} :=
  ⟨1873, pratt 1873 10 11 [2,2,2,2,3,3,13]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1889 : {q : ℕ // q.Prime} :=
  ⟨1889, pratt 1889 3 11 [2,2,2,2,2,59]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2003 : {q : ℕ // q.Prime} :=
  ⟨2003, pratt 2003 5 11 [2,7,11,13]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2011 : {q : ℕ // q.Prime} :=
  ⟨2011, pratt 2011 3 11 [2,3,5,67]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2017 : {q : ℕ // q.Prime} :=
  ⟨2017, pratt 2017 5 11 [2,2,2,2,2,3,3,7]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2063 : {q : ℕ // q.Prime} :=
  ⟨2063, pratt 2063 5 12 [2,1031]
    (cons_primes (by decide +kernel) (cons_primes (proved1031.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2081 : {q : ℕ // q.Prime} :=
  ⟨2081, pratt 2081 3 12 [2,2,2,2,2,5,13]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2099 : {q : ℕ // q.Prime} :=
  ⟨2099, pratt 2099 2 12 [2,1049]
    (cons_primes (by decide +kernel) (cons_primes (proved1049.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2113 : {q : ℕ // q.Prime} :=
  ⟨2113, pratt 2113 5 12 [2,2,2,2,2,2,3,11]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2129 : {q : ℕ // q.Prime} :=
  ⟨2129, pratt 2129 3 12 [2,2,2,2,7,19]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2131 : {q : ℕ // q.Prime} :=
  ⟨2131, pratt 2131 2 12 [2,3,5,71]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2237 : {q : ℕ // q.Prime} :=
  ⟨2237, pratt 2237 2 12 [2,2,13,43]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2273 : {q : ℕ // q.Prime} :=
  ⟨2273, pratt 2273 3 12 [2,2,2,2,2,71]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2281 : {q : ℕ // q.Prime} :=
  ⟨2281, pratt 2281 7 12 [2,2,2,3,5,19]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2287 : {q : ℕ // q.Prime} :=
  ⟨2287, pratt 2287 19 12 [2,3,3,127]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2309 : {q : ℕ // q.Prime} :=
  ⟨2309, pratt 2309 2 12 [2,2,577]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved577.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2333 : {q : ℕ // q.Prime} :=
  ⟨2333, pratt 2333 2 12 [2,2,11,53]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2341 : {q : ℕ // q.Prime} :=
  ⟨2341, pratt 2341 7 12 [2,2,3,3,5,13]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2371 : {q : ℕ // q.Prime} :=
  ⟨2371, pratt 2371 2 12 [2,3,5,79]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2389 : {q : ℕ // q.Prime} :=
  ⟨2389, pratt 2389 2 12 [2,2,3,199]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2393 : {q : ℕ // q.Prime} :=
  ⟨2393, pratt 2393 3 12 [2,2,2,13,23]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2417 : {q : ℕ // q.Prime} :=
  ⟨2417, pratt 2417 3 12 [2,2,2,2,151]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2539 : {q : ℕ // q.Prime} :=
  ⟨2539, pratt 2539 2 12 [2,3,3,3,47]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2549 : {q : ℕ // q.Prime} :=
  ⟨2549, pratt 2549 2 12 [2,2,7,7,13]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2591 : {q : ℕ // q.Prime} :=
  ⟨2591, pratt 2591 7 12 [2,5,7,37]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2671 : {q : ℕ // q.Prime} :=
  ⟨2671, pratt 2671 7 12 [2,3,5,89]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2689 : {q : ℕ // q.Prime} :=
  ⟨2689, pratt 2689 19 12 [2,2,2,2,2,2,2,3,7]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2719 : {q : ℕ // q.Prime} :=
  ⟨2719, pratt 2719 3 12 [2,3,3,151]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2741 : {q : ℕ // q.Prime} :=
  ⟨2741, pratt 2741 2 12 [2,2,5,137]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2801 : {q : ℕ // q.Prime} :=
  ⟨2801, pratt 2801 3 12 [2,2,2,2,5,5,7]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2851 : {q : ℕ // q.Prime} :=
  ⟨2851, pratt 2851 2 12 [2,3,5,5,19]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2903 : {q : ℕ // q.Prime} :=
  ⟨2903, pratt 2903 5 12 [2,1451]
    (cons_primes (by decide +kernel) (cons_primes (proved1451.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2917 : {q : ℕ // q.Prime} :=
  ⟨2917, pratt 2917 5 12 [2,2,3,3,3,3,3,3]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3019 : {q : ℕ // q.Prime} :=
  ⟨3019, pratt 3019 2 12 [2,3,503]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved503.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3041 : {q : ℕ // q.Prime} :=
  ⟨3041, pratt 3041 3 12 [2,2,2,2,2,5,19]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3109 : {q : ℕ // q.Prime} :=
  ⟨3109, pratt 3109 6 12 [2,2,3,7,37]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3163 : {q : ℕ // q.Prime} :=
  ⟨3163, pratt 3163 3 12 [2,3,17,31]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3203 : {q : ℕ // q.Prime} :=
  ⟨3203, pratt 3203 2 12 [2,1601]
    (cons_primes (by decide +kernel) (cons_primes (proved1601.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3229 : {q : ℕ // q.Prime} :=
  ⟨3229, pratt 3229 6 12 [2,2,3,269]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved269.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3319 : {q : ℕ // q.Prime} :=
  ⟨3319, pratt 3319 6 12 [2,3,7,79]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3343 : {q : ℕ // q.Prime} :=
  ⟨3343, pratt 3343 5 12 [2,3,557]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved557.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3347 : {q : ℕ // q.Prime} :=
  ⟨3347, pratt 3347 2 12 [2,7,239]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved239.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3361 : {q : ℕ // q.Prime} :=
  ⟨3361, pratt 3361 22 12 [2,2,2,2,2,3,5,7]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3433 : {q : ℕ // q.Prime} :=
  ⟨3433, pratt 3433 5 12 [2,2,2,3,11,13]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3461 : {q : ℕ // q.Prime} :=
  ⟨3461, pratt 3461 2 12 [2,2,5,173]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3593 : {q : ℕ // q.Prime} :=
  ⟨3593, pratt 3593 3 12 [2,2,2,449]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved449.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3617 : {q : ℕ // q.Prime} :=
  ⟨3617, pratt 3617 3 12 [2,2,2,2,2,113]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3643 : {q : ℕ // q.Prime} :=
  ⟨3643, pratt 3643 2 12 [2,3,607]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved607.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3677 : {q : ℕ // q.Prime} :=
  ⟨3677, pratt 3677 2 12 [2,2,919]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved919.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3769 : {q : ℕ // q.Prime} :=
  ⟨3769, pratt 3769 7 12 [2,2,2,3,157]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3821 : {q : ℕ // q.Prime} :=
  ⟨3821, pratt 3821 3 12 [2,2,5,191]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3833 : {q : ℕ // q.Prime} :=
  ⟨3833, pratt 3833 3 12 [2,2,2,479]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved479.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3889 : {q : ℕ // q.Prime} :=
  ⟨3889, pratt 3889 11 12 [2,2,2,2,3,3,3,3,3]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3911 : {q : ℕ // q.Prime} :=
  ⟨3911, pratt 3911 13 12 [2,5,17,23]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3923 : {q : ℕ // q.Prime} :=
  ⟨3923, pratt 3923 2 12 [2,37,53]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3943 : {q : ℕ // q.Prime} :=
  ⟨3943, pratt 3943 3 12 [2,3,3,3,73]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4049 : {q : ℕ // q.Prime} :=
  ⟨4049, pratt 4049 3 12 [2,2,2,2,11,23]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4057 : {q : ℕ // q.Prime} :=
  ⟨4057, pratt 4057 5 12 [2,2,2,3,13,13]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4099 : {q : ℕ // q.Prime} :=
  ⟨4099, pratt 4099 2 13 [2,3,683]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved683.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4259 : {q : ℕ // q.Prime} :=
  ⟨4259, pratt 4259 2 13 [2,2129]
    (cons_primes (by decide +kernel) (cons_primes (proved2129.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4271 : {q : ℕ // q.Prime} :=
  ⟨4271, pratt 4271 7 13 [2,5,7,61]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4337 : {q : ℕ // q.Prime} :=
  ⟨4337, pratt 4337 3 13 [2,2,2,2,271]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved271.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4519 : {q : ℕ // q.Prime} :=
  ⟨4519, pratt 4519 3 13 [2,3,3,251]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved251.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4549 : {q : ℕ // q.Prime} :=
  ⟨4549, pratt 4549 6 13 [2,2,3,379]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved379.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4651 : {q : ℕ // q.Prime} :=
  ⟨4651, pratt 4651 3 13 [2,3,5,5,31]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4723 : {q : ℕ // q.Prime} :=
  ⟨4723, pratt 4723 2 13 [2,3,787]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved787.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4787 : {q : ℕ // q.Prime} :=
  ⟨4787, pratt 4787 2 13 [2,2393]
    (cons_primes (by decide +kernel) (cons_primes (proved2393.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4801 : {q : ℕ // q.Prime} :=
  ⟨4801, pratt 4801 7 13 [2,2,2,2,2,2,3,5,5]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4817 : {q : ℕ // q.Prime} :=
  ⟨4817, pratt 4817 3 13 [2,2,2,2,7,43]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4933 : {q : ℕ // q.Prime} :=
  ⟨4933, pratt 4933 2 13 [2,2,3,3,137]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4937 : {q : ℕ // q.Prime} :=
  ⟨4937, pratt 4937 3 13 [2,2,2,617]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved617.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4987 : {q : ℕ // q.Prime} :=
  ⟨4987, pratt 4987 2 13 [2,3,3,277]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved277.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5101 : {q : ℕ // q.Prime} :=
  ⟨5101, pratt 5101 6 13 [2,2,3,5,5,17]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5153 : {q : ℕ // q.Prime} :=
  ⟨5153, pratt 5153 5 13 [2,2,2,2,2,7,23]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5333 : {q : ℕ // q.Prime} :=
  ⟨5333, pratt 5333 2 13 [2,2,31,43]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5417 : {q : ℕ // q.Prime} :=
  ⟨5417, pratt 5417 3 13 [2,2,2,677]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved677.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5419 : {q : ℕ // q.Prime} :=
  ⟨5419, pratt 5419 3 13 [2,3,3,7,43]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5431 : {q : ℕ // q.Prime} :=
  ⟨5431, pratt 5431 3 13 [2,3,5,181]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5441 : {q : ℕ // q.Prime} :=
  ⟨5441, pratt 5441 3 13 [2,2,2,2,2,2,5,17]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5501 : {q : ℕ // q.Prime} :=
  ⟨5501, pratt 5501 2 13 [2,2,5,5,5,11]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5527 : {q : ℕ // q.Prime} :=
  ⟨5527, pratt 5527 5 13 [2,3,3,307]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved307.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5737 : {q : ℕ // q.Prime} :=
  ⟨5737, pratt 5737 5 13 [2,2,2,3,239]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved239.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5743 : {q : ℕ // q.Prime} :=
  ⟨5743, pratt 5743 10 13 [2,3,3,11,29]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5791 : {q : ℕ // q.Prime} :=
  ⟨5791, pratt 5791 6 13 [2,3,5,193]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5869 : {q : ℕ // q.Prime} :=
  ⟨5869, pratt 5869 2 13 [2,2,3,3,163]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5903 : {q : ℕ // q.Prime} :=
  ⟨5903, pratt 5903 5 13 [2,13,227]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved227.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6011 : {q : ℕ // q.Prime} :=
  ⟨6011, pratt 6011 2 13 [2,5,601]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved601.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6073 : {q : ℕ // q.Prime} :=
  ⟨6073, pratt 6073 10 13 [2,2,2,3,11,23]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6079 : {q : ℕ // q.Prime} :=
  ⟨6079, pratt 6079 17 13 [2,3,1013]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1013.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6131 : {q : ℕ // q.Prime} :=
  ⟨6131, pratt 6131 2 13 [2,5,613]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved613.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6151 : {q : ℕ // q.Prime} :=
  ⟨6151, pratt 6151 3 13 [2,3,5,5,41]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6323 : {q : ℕ // q.Prime} :=
  ⟨6323, pratt 6323 2 13 [2,29,109]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6343 : {q : ℕ // q.Prime} :=
  ⟨6343, pratt 6343 3 13 [2,3,7,151]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6379 : {q : ℕ // q.Prime} :=
  ⟨6379, pratt 6379 2 13 [2,3,1063]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1063.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6473 : {q : ℕ // q.Prime} :=
  ⟨6473, pratt 6473 3 13 [2,2,2,809]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved809.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6841 : {q : ℕ // q.Prime} :=
  ⟨6841, pratt 6841 22 13 [2,2,2,3,3,5,19]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6863 : {q : ℕ // q.Prime} :=
  ⟨6863, pratt 6863 5 13 [2,47,73]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7219 : {q : ℕ // q.Prime} :=
  ⟨7219, pratt 7219 2 13 [2,3,3,401]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved401.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7229 : {q : ℕ // q.Prime} :=
  ⟨7229, pratt 7229 2 13 [2,2,13,139]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7283 : {q : ℕ // q.Prime} :=
  ⟨7283, pratt 7283 2 13 [2,11,331]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved331.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7433 : {q : ℕ // q.Prime} :=
  ⟨7433, pratt 7433 3 13 [2,2,2,929]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved929.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7643 : {q : ℕ // q.Prime} :=
  ⟨7643, pratt 7643 2 13 [2,3821]
    (cons_primes (by decide +kernel) (cons_primes (proved3821.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7681 : {q : ℕ // q.Prime} :=
  ⟨7681, pratt 7681 17 13 [2,2,2,2,2,2,2,2,2,3,5]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7927 : {q : ℕ // q.Prime} :=
  ⟨7927, pratt 7927 3 13 [2,3,1321]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1321.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved8291 : {q : ℕ // q.Prime} :=
  ⟨8291, pratt 8291 2 14 [2,5,829]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved829.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved8389 : {q : ℕ // q.Prime} :=
  ⟨8389, pratt 8389 6 14 [2,2,3,3,233]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved233.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved8629 : {q : ℕ // q.Prime} :=
  ⟨8629, pratt 8629 6 14 [2,2,3,719]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved719.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved9319 : {q : ℕ // q.Prime} :=
  ⟨9319, pratt 9319 3 14 [2,3,1553]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1553.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved9323 : {q : ℕ // q.Prime} :=
  ⟨9323, pratt 9323 2 14 [2,59,79]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved9419 : {q : ℕ // q.Prime} :=
  ⟨9419, pratt 9419 2 14 [2,17,277]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved277.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved9437 : {q : ℕ // q.Prime} :=
  ⟨9437, pratt 9437 2 14 [2,2,7,337]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved337.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved9439 : {q : ℕ // q.Prime} :=
  ⟨9439, pratt 9439 22 14 [2,3,11,11,13]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved9791 : {q : ℕ // q.Prime} :=
  ⟨9791, pratt 9791 11 14 [2,5,11,89]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved9901 : {q : ℕ // q.Prime} :=
  ⟨9901, pratt 9901 2 14 [2,2,3,3,5,5,11]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10067 : {q : ℕ // q.Prime} :=
  ⟨10067, pratt 10067 2 14 [2,7,719]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved719.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10069 : {q : ℕ // q.Prime} :=
  ⟨10069, pratt 10069 2 14 [2,2,3,839]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved839.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10091 : {q : ℕ // q.Prime} :=
  ⟨10091, pratt 10091 2 14 [2,5,1009]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1009.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10151 : {q : ℕ // q.Prime} :=
  ⟨10151, pratt 10151 7 14 [2,5,5,7,29]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10247 : {q : ℕ // q.Prime} :=
  ⟨10247, pratt 10247 5 14 [2,47,109]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10631 : {q : ℕ // q.Prime} :=
  ⟨10631, pratt 10631 11 14 [2,5,1063]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1063.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10667 : {q : ℕ // q.Prime} :=
  ⟨10667, pratt 10667 2 14 [2,5333]
    (cons_primes (by decide +kernel) (cons_primes (proved5333.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10847 : {q : ℕ // q.Prime} :=
  ⟨10847, pratt 10847 5 14 [2,11,17,29]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10859 : {q : ℕ // q.Prime} :=
  ⟨10859, pratt 10859 2 14 [2,61,89]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10861 : {q : ℕ // q.Prime} :=
  ⟨10861, pratt 10861 2 14 [2,2,3,5,181]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved11393 : {q : ℕ // q.Prime} :=
  ⟨11393, pratt 11393 3 14 [2,2,2,2,2,2,2,89]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved11579 : {q : ℕ // q.Prime} :=
  ⟨11579, pratt 11579 2 14 [2,7,827]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved827.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved11677 : {q : ℕ // q.Prime} :=
  ⟨11677, pratt 11677 2 14 [2,2,3,7,139]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved11807 : {q : ℕ // q.Prime} :=
  ⟨11807, pratt 11807 5 14 [2,5903]
    (cons_primes (by decide +kernel) (cons_primes (proved5903.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved12263 : {q : ℕ // q.Prime} :=
  ⟨12263, pratt 12263 5 14 [2,6131]
    (cons_primes (by decide +kernel) (cons_primes (proved6131.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved12491 : {q : ℕ // q.Prime} :=
  ⟨12491, pratt 12491 2 14 [2,5,1249]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1249.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved12589 : {q : ℕ // q.Prime} :=
  ⟨12589, pratt 12589 2 14 [2,2,3,1049]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1049.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved12893 : {q : ℕ // q.Prime} :=
  ⟨12893, pratt 12893 3 14 [2,2,11,293]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved293.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved13309 : {q : ℕ // q.Prime} :=
  ⟨13309, pratt 13309 6 14 [2,2,3,1109]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1109.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved13553 : {q : ℕ // q.Prime} :=
  ⟨13553, pratt 13553 3 14 [2,2,2,2,7,11,11]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved13729 : {q : ℕ // q.Prime} :=
  ⟨13729, pratt 13729 23 14 [2,2,2,2,2,3,11,13]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved13883 : {q : ℕ // q.Prime} :=
  ⟨13883, pratt 13883 2 14 [2,11,631]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved631.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved14011 : {q : ℕ // q.Prime} :=
  ⟨14011, pratt 14011 2 14 [2,3,5,467]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved467.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved14561 : {q : ℕ // q.Prime} :=
  ⟨14561, pratt 14561 6 14 [2,2,2,2,2,5,7,13]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved14669 : {q : ℕ // q.Prime} :=
  ⟨14669, pratt 14669 2 14 [2,2,19,193]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved14759 : {q : ℕ // q.Prime} :=
  ⟨14759, pratt 14759 17 14 [2,47,157]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved14867 : {q : ℕ // q.Prime} :=
  ⟨14867, pratt 14867 2 14 [2,7433]
    (cons_primes (by decide +kernel) (cons_primes (proved7433.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved15161 : {q : ℕ // q.Prime} :=
  ⟨15161, pratt 15161 3 14 [2,2,2,5,379]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved379.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved15263 : {q : ℕ // q.Prime} :=
  ⟨15263, pratt 15263 5 14 [2,13,587]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved587.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved15287 : {q : ℕ // q.Prime} :=
  ⟨15287, pratt 15287 5 14 [2,7643]
    (cons_primes (by decide +kernel) (cons_primes (proved7643.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved15377 : {q : ℕ // q.Prime} :=
  ⟨15377, pratt 15377 3 14 [2,2,2,2,31,31]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved15787 : {q : ℕ // q.Prime} :=
  ⟨15787, pratt 15787 2 14 [2,3,3,877]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved877.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved15817 : {q : ℕ // q.Prime} :=
  ⟨15817, pratt 15817 5 14 [2,2,2,3,659]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved659.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved16091 : {q : ℕ // q.Prime} :=
  ⟨16091, pratt 16091 6 14 [2,5,1609]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1609.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved16253 : {q : ℕ // q.Prime} :=
  ⟨16253, pratt 16253 2 14 [2,2,17,239]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved239.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved16729 : {q : ℕ // q.Prime} :=
  ⟨16729, pratt 16729 13 15 [2,2,2,3,17,41]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved17041 : {q : ℕ // q.Prime} :=
  ⟨17041, pratt 17041 7 15 [2,2,2,2,3,5,71]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved17519 : {q : ℕ // q.Prime} :=
  ⟨17519, pratt 17519 13 15 [2,19,461]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved461.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved17959 : {q : ℕ // q.Prime} :=
  ⟨17959, pratt 17959 6 15 [2,3,41,73]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved18077 : {q : ℕ // q.Prime} :=
  ⟨18077, pratt 18077 2 15 [2,2,4519]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved4519.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved18839 : {q : ℕ // q.Prime} :=
  ⟨18839, pratt 18839 7 15 [2,9419]
    (cons_primes (by decide +kernel) (cons_primes (proved9419.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved18899 : {q : ℕ // q.Prime} :=
  ⟨18899, pratt 18899 2 15 [2,11,859]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved859.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved19553 : {q : ℕ // q.Prime} :=
  ⟨19553, pratt 19553 3 15 [2,2,2,2,2,13,47]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved19583 : {q : ℕ // q.Prime} :=
  ⟨19583, pratt 19583 5 15 [2,9791]
    (cons_primes (by decide +kernel) (cons_primes (proved9791.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved20011 : {q : ℕ // q.Prime} :=
  ⟨20011, pratt 20011 12 15 [2,3,5,23,29]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved20113 : {q : ℕ // q.Prime} :=
  ⟨20113, pratt 20113 10 15 [2,2,2,2,3,419]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved419.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved20183 : {q : ℕ // q.Prime} :=
  ⟨20183, pratt 20183 5 15 [2,10091]
    (cons_primes (by decide +kernel) (cons_primes (proved10091.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved20369 : {q : ℕ // q.Prime} :=
  ⟨20369, pratt 20369 3 15 [2,2,2,2,19,67]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved20899 : {q : ℕ // q.Prime} :=
  ⟨20899, pratt 20899 2 15 [2,3,3,3,3,3,43]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved21169 : {q : ℕ // q.Prime} :=
  ⟨21169, pratt 21169 13 15 [2,2,2,2,3,3,3,7,7]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved21221 : {q : ℕ // q.Prime} :=
  ⟨21221, pratt 21221 2 15 [2,2,5,1061]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1061.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved21317 : {q : ℕ // q.Prime} :=
  ⟨21317, pratt 21317 2 15 [2,2,73,73]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved22259 : {q : ℕ // q.Prime} :=
  ⟨22259, pratt 22259 2 15 [2,31,359]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved359.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved22349 : {q : ℕ // q.Prime} :=
  ⟨22349, pratt 22349 2 15 [2,2,37,151]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved22453 : {q : ℕ // q.Prime} :=
  ⟨22453, pratt 22453 5 15 [2,2,3,1871]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1871.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved22901 : {q : ℕ // q.Prime} :=
  ⟨22901, pratt 22901 2 15 [2,2,5,5,229]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved229.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved23159 : {q : ℕ // q.Prime} :=
  ⟨23159, pratt 23159 11 15 [2,11579]
    (cons_primes (by decide +kernel) (cons_primes (proved11579.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved24137 : {q : ℕ // q.Prime} :=
  ⟨24137, pratt 24137 3 15 [2,2,2,7,431]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved431.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved24317 : {q : ℕ // q.Prime} :=
  ⟨24317, pratt 24317 2 15 [2,2,6079]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved6079.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved24391 : {q : ℕ // q.Prime} :=
  ⟨24391, pratt 24391 3 15 [2,3,3,5,271]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved271.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved24517 : {q : ℕ // q.Prime} :=
  ⟨24517, pratt 24517 5 15 [2,2,3,3,3,227]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved227.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved26119 : {q : ℕ // q.Prime} :=
  ⟨26119, pratt 26119 3 15 [2,3,3,1451]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1451.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved26777 : {q : ℕ // q.Prime} :=
  ⟨26777, pratt 26777 3 15 [2,2,2,3347]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved3347.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved27653 : {q : ℕ // q.Prime} :=
  ⟨27653, pratt 27653 2 15 [2,2,31,223]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved223.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved27767 : {q : ℕ // q.Prime} :=
  ⟨27767, pratt 27767 5 15 [2,13883]
    (cons_primes (by decide +kernel) (cons_primes (proved13883.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved27809 : {q : ℕ // q.Prime} :=
  ⟨27809, pratt 27809 3 15 [2,2,2,2,2,11,79]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved28837 : {q : ℕ // q.Prime} :=
  ⟨28837, pratt 28837 2 15 [2,2,3,3,3,3,89]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved29599 : {q : ℕ // q.Prime} :=
  ⟨29599, pratt 29599 13 15 [2,3,4933]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved4933.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved31319 : {q : ℕ // q.Prime} :=
  ⟨31319, pratt 31319 7 15 [2,7,2237]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2237.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved31511 : {q : ℕ // q.Prime} :=
  ⟨31511, pratt 31511 7 15 [2,5,23,137]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved32183 : {q : ℕ // q.Prime} :=
  ⟨32183, pratt 32183 5 15 [2,16091]
    (cons_primes (by decide +kernel) (cons_primes (proved16091.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved32507 : {q : ℕ // q.Prime} :=
  ⟨32507, pratt 32507 2 15 [2,16253]
    (cons_primes (by decide +kernel) (cons_primes (proved16253.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved32831 : {q : ℕ // q.Prime} :=
  ⟨32831, pratt 32831 13 16 [2,5,7,7,67]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved33569 : {q : ℕ // q.Prime} :=
  ⟨33569, pratt 33569 3 16 [2,2,2,2,2,1049]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1049.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved34031 : {q : ℕ // q.Prime} :=
  ⟨34031, pratt 34031 7 16 [2,5,41,83]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved34141 : {q : ℕ // q.Prime} :=
  ⟨34141, pratt 34141 2 16 [2,2,3,5,569]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved569.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved34913 : {q : ℕ // q.Prime} :=
  ⟨34913, pratt 34913 3 16 [2,2,2,2,2,1091]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1091.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved34939 : {q : ℕ // q.Prime} :=
  ⟨34939, pratt 34939 2 16 [2,3,3,3,647]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved647.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved35027 : {q : ℕ // q.Prime} :=
  ⟨35027, pratt 35027 2 16 [2,83,211]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved211.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved36241 : {q : ℕ // q.Prime} :=
  ⟨36241, pratt 36241 19 16 [2,2,2,2,3,5,151]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved36709 : {q : ℕ // q.Prime} :=
  ⟨36709, pratt 36709 2 16 [2,2,3,7,19,23]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved36929 : {q : ℕ // q.Prime} :=
  ⟨36929, pratt 36929 3 16 [2,2,2,2,2,2,577]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved577.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved37549 : {q : ℕ // q.Prime} :=
  ⟨37549, pratt 37549 2 16 [2,2,3,3,7,149]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved37573 : {q : ℕ // q.Prime} :=
  ⟨37573, pratt 37573 5 16 [2,2,3,31,101]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved37799 : {q : ℕ // q.Prime} :=
  ⟨37799, pratt 37799 11 16 [2,18899]
    (cons_primes (by decide +kernel) (cons_primes (proved18899.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved38713 : {q : ℕ // q.Prime} :=
  ⟨38713, pratt 38713 5 16 [2,2,2,3,1613]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1613.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved41231 : {q : ℕ // q.Prime} :=
  ⟨41231, pratt 41231 7 16 [2,5,7,19,31]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved42403 : {q : ℕ // q.Prime} :=
  ⟨42403, pratt 42403 2 16 [2,3,37,191]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved42467 : {q : ℕ // q.Prime} :=
  ⟨42467, pratt 42467 5 16 [2,17,1249]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1249.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved44699 : {q : ℕ // q.Prime} :=
  ⟨44699, pratt 44699 2 16 [2,22349]
    (cons_primes (by decide +kernel) (cons_primes (proved22349.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved45233 : {q : ℕ // q.Prime} :=
  ⟨45233, pratt 45233 3 16 [2,2,2,2,11,257]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved257.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved46507 : {q : ℕ // q.Prime} :=
  ⟨46507, pratt 46507 2 16 [2,3,23,337]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved337.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved46591 : {q : ℕ // q.Prime} :=
  ⟨46591, pratt 46591 6 16 [2,3,5,1553]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1553.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved50129 : {q : ℕ // q.Prime} :=
  ⟨50129, pratt 50129 3 16 [2,2,2,2,13,241]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved241.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved52163 : {q : ℕ // q.Prime} :=
  ⟨52163, pratt 52163 2 16 [2,11,2371]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2371.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved52973 : {q : ℕ // q.Prime} :=
  ⟨52973, pratt 52973 2 16 [2,2,17,19,41]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved54133 : {q : ℕ // q.Prime} :=
  ⟨54133, pratt 54133 5 16 [2,2,3,13,347]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved347.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved54293 : {q : ℕ // q.Prime} :=
  ⟨54293, pratt 54293 2 16 [2,2,7,7,277]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved277.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved55721 : {q : ℕ // q.Prime} :=
  ⟨55721, pratt 55721 3 16 [2,2,2,5,7,199]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved56401 : {q : ℕ // q.Prime} :=
  ⟨56401, pratt 56401 13 16 [2,2,2,2,3,5,5,47]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved57467 : {q : ℕ // q.Prime} :=
  ⟨57467, pratt 57467 2 16 [2,59,487]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved487.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved61469 : {q : ℕ // q.Prime} :=
  ⟨61469, pratt 61469 2 16 [2,2,11,11,127]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved62299 : {q : ℕ // q.Prime} :=
  ⟨62299, pratt 62299 2 16 [2,3,3,3461]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved3461.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved64579 : {q : ℕ // q.Prime} :=
  ⟨64579, pratt 64579 2 16 [2,3,47,229]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved229.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved65293 : {q : ℕ // q.Prime} :=
  ⟨65293, pratt 65293 2 16 [2,2,3,5441]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved5441.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved66509 : {q : ℕ // q.Prime} :=
  ⟨66509, pratt 66509 2 17 [2,2,13,1279]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1279.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved67139 : {q : ℕ // q.Prime} :=
  ⟨67139, pratt 67139 2 17 [2,33569]
    (cons_primes (by decide +kernel) (cons_primes (proved33569.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved72497 : {q : ℕ // q.Prime} :=
  ⟨72497, pratt 72497 5 17 [2,2,2,2,23,197]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved73859 : {q : ℕ // q.Prime} :=
  ⟨73859, pratt 73859 2 17 [2,36929]
    (cons_primes (by decide +kernel) (cons_primes (proved36929.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved74209 : {q : ℕ // q.Prime} :=
  ⟨74209, pratt 74209 19 17 [2,2,2,2,2,3,773]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved773.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved80681 : {q : ℕ // q.Prime} :=
  ⟨80681, pratt 80681 3 17 [2,2,2,5,2017]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2017.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved81559 : {q : ℕ // q.Prime} :=
  ⟨81559, pratt 81559 6 17 [2,3,3,23,197]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved81677 : {q : ℕ // q.Prime} :=
  ⟨81677, pratt 81677 3 17 [2,2,7,2917]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2917.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved85049 : {q : ℕ // q.Prime} :=
  ⟨85049, pratt 85049 3 17 [2,2,2,10631]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved10631.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved86291 : {q : ℕ // q.Prime} :=
  ⟨86291, pratt 86291 2 17 [2,5,8629]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved8629.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved92173 : {q : ℕ // q.Prime} :=
  ⟨92173, pratt 92173 2 17 [2,2,3,7681]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved7681.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved93787 : {q : ℕ // q.Prime} :=
  ⟨93787, pratt 93787 7 17 [2,3,7,7,11,29]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved93871 : {q : ℕ // q.Prime} :=
  ⟨93871, pratt 93871 3 17 [2,3,3,5,7,149]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved97499 : {q : ℕ // q.Prime} :=
  ⟨97499, pratt 97499 2 17 [2,29,41,41]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved97649 : {q : ℕ // q.Prime} :=
  ⟨97649, pratt 97649 3 17 [2,2,2,2,17,359]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved359.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved101999 : {q : ℕ // q.Prime} :=
  ⟨101999, pratt 101999 7 17 [2,13,3923]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved3923.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved104231 : {q : ℕ // q.Prime} :=
  ⟨104231, pratt 104231 7 17 [2,5,7,1489]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1489.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved105401 : {q : ℕ // q.Prime} :=
  ⟨105401, pratt 105401 3 17 [2,2,2,5,5,17,31]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved106349 : {q : ℕ // q.Prime} :=
  ⟨106349, pratt 106349 2 17 [2,2,11,2417]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2417.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved108587 : {q : ℕ // q.Prime} :=
  ⟨108587, pratt 108587 2 17 [2,54293]
    (cons_primes (by decide +kernel) (cons_primes (proved54293.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved108643 : {q : ℕ // q.Prime} :=
  ⟨108643, pratt 108643 5 17 [2,3,19,953]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved953.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved110813 : {q : ℕ // q.Prime} :=
  ⟨110813, pratt 110813 2 17 [2,2,13,2131]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2131.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved114773 : {q : ℕ // q.Prime} :=
  ⟨114773, pratt 114773 2 17 [2,2,7,4099]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved4099.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved114973 : {q : ℕ // q.Prime} :=
  ⟨114973, pratt 114973 6 17 [2,2,3,11,13,67]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved118831 : {q : ℕ // q.Prime} :=
  ⟨118831, pratt 118831 3 17 [2,3,5,17,233]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved233.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved125591 : {q : ℕ // q.Prime} :=
  ⟨125591, pratt 125591 11 17 [2,5,19,661]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved661.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved133153 : {q : ℕ // q.Prime} :=
  ⟨133153, pratt 133153 7 18 [2,2,2,2,2,3,19,73]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved136649 : {q : ℕ // q.Prime} :=
  ⟨136649, pratt 136649 3 18 [2,2,2,19,29,31]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved142369 : {q : ℕ // q.Prime} :=
  ⟨142369, pratt 142369 11 18 [2,2,2,2,2,3,1483]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1483.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved144013 : {q : ℕ // q.Prime} :=
  ⟨144013, pratt 144013 2 18 [2,2,3,11,1091]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1091.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved145531 : {q : ℕ // q.Prime} :=
  ⟨145531, pratt 145531 7 18 [2,3,3,3,5,7,7,11]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved146837 : {q : ℕ // q.Prime} :=
  ⟨146837, pratt 146837 2 18 [2,2,36709]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved36709.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved147319 : {q : ℕ // q.Prime} :=
  ⟨147319, pratt 147319 3 18 [2,3,43,571]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved571.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved150791 : {q : ℕ // q.Prime} :=
  ⟨150791, pratt 150791 7 18 [2,5,17,887]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved887.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved152833 : {q : ℕ // q.Prime} :=
  ⟨152833, pratt 152833 5 18 [2,2,2,2,2,2,2,2,3,199]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved166613 : {q : ℕ // q.Prime} :=
  ⟨166613, pratt 166613 2 18 [2,2,23,1811]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1811.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved170099 : {q : ℕ // q.Prime} :=
  ⟨170099, pratt 170099 2 18 [2,85049]
    (cons_primes (by decide +kernel) (cons_primes (proved85049.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved172597 : {q : ℕ // q.Prime} :=
  ⟨172597, pratt 172597 2 18 [2,2,3,19,757]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved757.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved177953 : {q : ℕ // q.Prime} :=
  ⟨177953, pratt 177953 3 18 [2,2,2,2,2,67,83]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved185323 : {q : ℕ // q.Prime} :=
  ⟨185323, pratt 185323 2 18 [2,3,67,461]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved461.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved203321 : {q : ℕ // q.Prime} :=
  ⟨203321, pratt 203321 3 18 [2,2,2,5,13,17,23]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved203999 : {q : ℕ // q.Prime} :=
  ⟨203999, pratt 203999 11 18 [2,101999]
    (cons_primes (by decide +kernel) (cons_primes (proved101999.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved208139 : {q : ℕ // q.Prime} :=
  ⟨208139, pratt 208139 2 18 [2,7,14867]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved14867.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved209569 : {q : ℕ // q.Prime} :=
  ⟨209569, pratt 209569 7 18 [2,2,2,2,2,3,37,59]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved214741 : {q : ℕ // q.Prime} :=
  ⟨214741, pratt 214741 6 18 [2,2,3,3,5,1193]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1193.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved218623 : {q : ℕ // q.Prime} :=
  ⟨218623, pratt 218623 5 18 [2,3,83,439]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved439.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved222199 : {q : ℕ // q.Prime} :=
  ⟨222199, pratt 222199 3 18 [2,3,29,1277]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1277.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved232597 : {q : ℕ // q.Prime} :=
  ⟨232597, pratt 232597 2 18 [2,2,3,3,7,13,71]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved244379 : {q : ℕ // q.Prime} :=
  ⟨244379, pratt 244379 2 18 [2,19,59,109]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved258317 : {q : ℕ // q.Prime} :=
  ⟨258317, pratt 258317 2 18 [2,2,64579]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved64579.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved264059 : {q : ℕ // q.Prime} :=
  ⟨264059, pratt 264059 2 19 [2,31,4259]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved4259.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved272183 : {q : ℕ // q.Prime} :=
  ⟨272183, pratt 272183 5 19 [2,23,61,97]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved283111 : {q : ℕ // q.Prime} :=
  ⟨283111, pratt 283111 3 19 [2,3,5,9437]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved9437.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved285227 : {q : ℕ // q.Prime} :=
  ⟨285227, pratt 285227 2 19 [2,17,8389]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved8389.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved289573 : {q : ℕ // q.Prime} :=
  ⟨289573, pratt 289573 2 19 [2,2,3,59,409]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved409.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved299603 : {q : ℕ // q.Prime} :=
  ⟨299603, pratt 299603 2 19 [2,59,2539]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2539.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved308999 : {q : ℕ // q.Prime} :=
  ⟨308999, pratt 308999 11 19 [2,43,3593]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved3593.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved314491 : {q : ℕ // q.Prime} :=
  ⟨314491, pratt 314491 3 19 [2,3,5,11,953]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved953.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved316301 : {q : ℕ // q.Prime} :=
  ⟨316301, pratt 316301 2 19 [2,2,5,5,3163]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved3163.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved318077 : {q : ℕ // q.Prime} :=
  ⟨318077, pratt 318077 2 19 [2,2,11,7229]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved7229.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved319169 : {q : ℕ // q.Prime} :=
  ⟨319169, pratt 319169 3 19 [2,2,2,2,2,2,4987]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved4987.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved325411 : {q : ℕ // q.Prime} :=
  ⟨325411, pratt 325411 7 19 [2,3,5,10847]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved10847.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved325439 : {q : ℕ // q.Prime} :=
  ⟨325439, pratt 325439 7 19 [2,29,31,181]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved339211 : {q : ℕ // q.Prime} :=
  ⟨339211, pratt 339211 2 19 [2,3,3,5,3769]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved3769.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved339527 : {q : ℕ // q.Prime} :=
  ⟨339527, pratt 339527 10 19 [2,11,11,23,61]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved353471 : {q : ℕ // q.Prime} :=
  ⟨353471, pratt 353471 17 19 [2,5,13,2719]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2719.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved371587 : {q : ℕ // q.Prime} :=
  ⟨371587, pratt 371587 2 19 [2,3,17,3643]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved3643.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved374879 : {q : ℕ // q.Prime} :=
  ⟨374879, pratt 374879 7 19 [2,7,26777]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved26777.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved375563 : {q : ℕ // q.Prime} :=
  ⟨375563, pratt 375563 2 19 [2,11,43,397]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved397.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved380881 : {q : ℕ // q.Prime} :=
  ⟨380881, pratt 380881 44 19 [2,2,2,2,3,3,5,23,23]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved387397 : {q : ℕ // q.Prime} :=
  ⟨387397, pratt 387397 5 19 [2,2,3,3,3,17,211]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved211.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved417181 : {q : ℕ // q.Prime} :=
  ⟨417181, pratt 417181 2 19 [2,2,3,5,17,409]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved409.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved419161 : {q : ℕ // q.Prime} :=
  ⟨419161, pratt 419161 11 19 [2,2,2,3,5,7,499]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved499.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved432073 : {q : ℕ // q.Prime} :=
  ⟨432073, pratt 432073 10 19 [2,2,2,3,3,17,353]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved353.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved454303 : {q : ℕ // q.Prime} :=
  ⟨454303, pratt 454303 3 19 [2,3,3,3,47,179]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved476479 : {q : ℕ // q.Prime} :=
  ⟨476479, pratt 476479 3 19 [2,3,3,103,257]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved257.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved488759 : {q : ℕ // q.Prime} :=
  ⟨488759, pratt 488759 13 19 [2,244379]
    (cons_primes (by decide +kernel) (cons_primes (proved244379.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved493291 : {q : ℕ // q.Prime} :=
  ⟨493291, pratt 493291 34 19 [2,3,3,3,3,3,5,7,29]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved499607 : {q : ℕ // q.Prime} :=
  ⟨499607, pratt 499607 5 19 [2,23,10861]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved10861.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved519509 : {q : ℕ // q.Prime} :=
  ⟨519509, pratt 519509 2 19 [2,2,11,11807]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved11807.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved530597 : {q : ℕ // q.Prime} :=
  ⟨530597, pratt 530597 2 20 [2,2,11,31,389]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved389.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved531877 : {q : ℕ // q.Prime} :=
  ⟨531877, pratt 531877 5 20 [2,2,3,127,349]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved349.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved532781 : {q : ℕ // q.Prime} :=
  ⟨532781, pratt 532781 2 20 [2,2,5,17,1567]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1567.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved551093 : {q : ℕ // q.Prime} :=
  ⟨551093, pratt 551093 2 20 [2,2,311,443]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved311.property) (cons_primes (proved443.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved620579 : {q : ℕ // q.Prime} :=
  ⟨620579, pratt 620579 2 20 [2,7,19,2333]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2333.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved638059 : {q : ℕ // q.Prime} :=
  ⟨638059, pratt 638059 3 20 [2,3,19,29,193]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved660731 : {q : ℕ // q.Prime} :=
  ⟨660731, pratt 660731 2 20 [2,5,7,9439]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved9439.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved683437 : {q : ℕ // q.Prime} :=
  ⟨683437, pratt 683437 5 20 [2,2,3,13,13,337]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved337.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved687031 : {q : ℕ // q.Prime} :=
  ⟨687031, pratt 687031 3 20 [2,3,5,22901]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved22901.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved706141 : {q : ℕ // q.Prime} :=
  ⟨706141, pratt 706141 2 20 [2,2,3,3,5,3923]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved3923.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved737291 : {q : ℕ // q.Prime} :=
  ⟨737291, pratt 737291 6 20 [2,5,17,4337]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved4337.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved740161 : {q : ℕ // q.Prime} :=
  ⟨740161, pratt 740161 13 20 [2,2,2,2,2,2,3,3,5,257]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved257.property) empty_primes))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved798757 : {q : ℕ // q.Prime} :=
  ⟨798757, pratt 798757 2 20 [2,2,3,7,37,257]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved257.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved855499 : {q : ℕ // q.Prime} :=
  ⟨855499, pratt 855499 2 20 [2,3,7,20369]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved20369.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved862033 : {q : ℕ // q.Prime} :=
  ⟨862033, pratt 862033 10 20 [2,2,2,2,3,17959]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved17959.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved882389 : {q : ℕ // q.Prime} :=
  ⟨882389, pratt 882389 2 20 [2,2,13,71,239]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved239.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved888047 : {q : ℕ // q.Prime} :=
  ⟨888047, pratt 888047 5 20 [2,17,26119]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved26119.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved906767 : {q : ℕ // q.Prime} :=
  ⟨906767, pratt 906767 5 20 [2,7,239,271]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved239.property) (cons_primes (proved271.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved922309 : {q : ℕ // q.Prime} :=
  ⟨922309, pratt 922309 2 20 [2,2,3,151,509]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved509.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved930229 : {q : ℕ // q.Prime} :=
  ⟨930229, pratt 930229 2 20 [2,2,3,13,67,89]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved930389 : {q : ℕ // q.Prime} :=
  ⟨930389, pratt 930389 2 20 [2,2,232597]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved232597.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved955841 : {q : ℕ // q.Prime} :=
  ⟨955841, pratt 955841 3 20 [2,2,2,2,2,2,5,29,103]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved974497 : {q : ℕ // q.Prime} :=
  ⟨974497, pratt 974497 7 20 [2,2,2,2,2,3,10151]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved10151.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1065689 : {q : ℕ // q.Prime} :=
  ⟨1065689, pratt 1065689 3 21 [2,2,2,13,10247]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved10247.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1077673 : {q : ℕ // q.Prime} :=
  ⟨1077673, pratt 1077673 5 21 [2,2,2,3,83,541]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved541.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1086103 : {q : ℕ // q.Prime} :=
  ⟨1086103, pratt 1086103 3 21 [2,3,3,3,20113]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved20113.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1117433 : {q : ℕ // q.Prime} :=
  ⟨1117433, pratt 1117433 3 21 [2,2,2,23,6073]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved6073.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1146953 : {q : ℕ // q.Prime} :=
  ⟨1146953, pratt 1146953 3 21 [2,2,2,307,467]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved307.property) (cons_primes (proved467.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1209931 : {q : ℕ // q.Prime} :=
  ⟨1209931, pratt 1209931 2 21 [2,3,5,31,1301]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1301.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1230631 : {q : ℕ // q.Prime} :=
  ⟨1230631, pratt 1230631 3 21 [2,3,5,17,19,127]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1231387 : {q : ℕ // q.Prime} :=
  ⟨1231387, pratt 1231387 14 21 [2,3,13,15787]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved15787.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1423589 : {q : ℕ // q.Prime} :=
  ⟨1423589, pratt 1423589 2 21 [2,2,479,743]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved479.property) (cons_primes (proved743.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1478231 : {q : ℕ // q.Prime} :=
  ⟨1478231, pratt 1478231 29 21 [2,5,13,83,137]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1610837 : {q : ℕ // q.Prime} :=
  ⟨1610837, pratt 1610837 2 21 [2,2,283,1423]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved283.property) (cons_primes (proved1423.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1688443 : {q : ℕ // q.Prime} :=
  ⟨1688443, pratt 1688443 2 21 [2,3,7,7,5743]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved5743.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1764779 : {q : ℕ // q.Prime} :=
  ⟨1764779, pratt 1764779 2 21 [2,882389]
    (cons_primes (by decide +kernel) (cons_primes (proved882389.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1812817 : {q : ℕ // q.Prime} :=
  ⟨1812817, pratt 1812817 5 21 [2,2,2,2,3,3,12589]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved12589.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1817213 : {q : ℕ // q.Prime} :=
  ⟨1817213, pratt 1817213 2 21 [2,2,454303]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved454303.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1897807 : {q : ℕ // q.Prime} :=
  ⟨1897807, pratt 1897807 3 21 [2,3,316301]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved316301.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1951633 : {q : ℕ // q.Prime} :=
  ⟨1951633, pratt 1951633 5 21 [2,2,2,2,3,3,13553]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved13553.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2039981 : {q : ℕ // q.Prime} :=
  ⟨2039981, pratt 2039981 2 21 [2,2,5,101999]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved101999.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2064113 : {q : ℕ // q.Prime} :=
  ⟨2064113, pratt 2064113 3 21 [2,2,2,2,23,71,79]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2093347 : {q : ℕ // q.Prime} :=
  ⟨2093347, pratt 2093347 3 21 [2,3,3,17,6841]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved6841.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2218063 : {q : ℕ // q.Prime} :=
  ⟨2218063, pratt 2218063 3 22 [2,3,7,11,4801]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved4801.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2733749 : {q : ℕ // q.Prime} :=
  ⟨2733749, pratt 2733749 2 22 [2,2,683437]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved683437.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2847179 : {q : ℕ // q.Prime} :=
  ⟨2847179, pratt 2847179 2 22 [2,1423589]
    (cons_primes (by decide +kernel) (cons_primes (proved1423589.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2854367 : {q : ℕ // q.Prime} :=
  ⟨2854367, pratt 2854367 5 22 [2,887,1609]
    (cons_primes (by decide +kernel) (cons_primes (proved887.property) (cons_primes (proved1609.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2964097 : {q : ℕ // q.Prime} :=
  ⟨2964097, pratt 2964097 7 22 [2,2,2,2,2,2,2,3,3,31,83]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2996663 : {q : ℕ // q.Prime} :=
  ⟨2996663, pratt 2996663 5 22 [2,313,4787]
    (cons_primes (by decide +kernel) (cons_primes (proved313.property) (cons_primes (proved4787.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3091367 : {q : ℕ // q.Prime} :=
  ⟨3091367, pratt 3091367 5 22 [2,647,2389]
    (cons_primes (by decide +kernel) (cons_primes (proved647.property) (cons_primes (proved2389.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3130327 : {q : ℕ // q.Prime} :=
  ⟨3130327, pratt 3130327 5 22 [2,3,3,3,3,3,3,19,113]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3278983 : {q : ℕ // q.Prime} :=
  ⟨3278983, pratt 3278983 3 22 [2,3,7,7,19,587]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved587.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3307727 : {q : ℕ // q.Prime} :=
  ⟨3307727, pratt 3307727 5 22 [2,37,44699]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved44699.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3382451 : {q : ℕ // q.Prime} :=
  ⟨3382451, pratt 3382451 2 22 [2,5,5,61,1109]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1109.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3442759 : {q : ℕ // q.Prime} :=
  ⟨3442759, pratt 3442759 6 22 [2,3,11,52163]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved52163.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3626561 : {q : ℕ // q.Prime} :=
  ⟨3626561, pratt 3626561 3 22 [2,2,2,2,2,2,5,7,1619]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1619.property) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3674291 : {q : ℕ // q.Prime} :=
  ⟨3674291, pratt 3674291 2 22 [2,5,79,4651]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved4651.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3758281 : {q : ℕ // q.Prime} :=
  ⟨3758281, pratt 3758281 11 22 [2,2,2,3,5,31319]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved31319.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4106551 : {q : ℕ // q.Prime} :=
  ⟨4106551, pratt 4106551 7 22 [2,3,5,5,7,3911]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved3911.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4156073 : {q : ℕ // q.Prime} :=
  ⟨4156073, pratt 4156073 3 22 [2,2,2,519509]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved519509.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4925549 : {q : ℕ // q.Prime} :=
  ⟨4925549, pratt 4925549 2 23 [2,2,1231387]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1231387.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5067739 : {q : ℕ // q.Prime} :=
  ⟨5067739, pratt 5067739 2 23 [2,3,3,3,13,7219]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved7219.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5150947 : {q : ℕ // q.Prime} :=
  ⟨5150947, pratt 5150947 2 23 [2,3,409,2099]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved409.property) (cons_primes (proved2099.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5467499 : {q : ℕ // q.Prime} :=
  ⟨5467499, pratt 5467499 2 23 [2,2733749]
    (cons_primes (by decide +kernel) (cons_primes (proved2733749.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5516179 : {q : ℕ // q.Prime} :=
  ⟨5516179, pratt 5516179 2 23 [2,3,277,3319]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved277.property) (cons_primes (proved3319.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5694761 : {q : ℕ // q.Prime} :=
  ⟨5694761, pratt 5694761 3 23 [2,2,2,5,142369]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved142369.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5736611 : {q : ℕ // q.Prime} :=
  ⟨5736611, pratt 5736611 2 23 [2,5,11,11,11,431]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved431.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5898329 : {q : ℕ // q.Prime} :=
  ⟨5898329, pratt 5898329 3 23 [2,2,2,737291]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved737291.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5993327 : {q : ℕ // q.Prime} :=
  ⟨5993327, pratt 5993327 5 23 [2,2996663]
    (cons_primes (by decide +kernel) (cons_primes (proved2996663.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6115297 : {q : ℕ // q.Prime} :=
  ⟨6115297, pratt 6115297 5 23 [2,2,2,2,2,3,11,5791]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved5791.property) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6644837 : {q : ℕ // q.Prime} :=
  ⟨6644837, pratt 6644837 2 23 [2,2,11,11,13729]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved13729.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6684749 : {q : ℕ // q.Prime} :=
  ⟨6684749, pratt 6684749 2 23 [2,2,7,193,1237]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1237.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7389259 : {q : ℕ // q.Prime} :=
  ⟨7389259, pratt 7389259 2 23 [2,3,29,42467]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved42467.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7412921 : {q : ℕ // q.Prime} :=
  ⟨7412921, pratt 7412921 6 23 [2,2,2,5,185323]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved185323.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7415977 : {q : ℕ // q.Prime} :=
  ⟨7415977, pratt 7415977 11 23 [2,2,2,3,308999]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved308999.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7687139 : {q : ℕ // q.Prime} :=
  ⟨7687139, pratt 7687139 2 23 [2,1439,2671]
    (cons_primes (by decide +kernel) (cons_primes (proved1439.property) (cons_primes (proved2671.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7746839 : {q : ℕ // q.Prime} :=
  ⟨7746839, pratt 7746839 7 23 [2,11,31,37,307]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved307.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7897453 : {q : ℕ // q.Prime} :=
  ⟨7897453, pratt 7897453 2 23 [2,2,3,17,38713]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved38713.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7927109 : {q : ℕ // q.Prime} :=
  ⟨7927109, pratt 7927109 2 23 [2,2,7,283111]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved283111.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved8054999 : {q : ℕ // q.Prime} :=
  ⟨8054999, pratt 8054999 7 23 [2,7,79,7283]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved7283.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved8186869 : {q : ℕ // q.Prime} :=
  ⟨8186869, pratt 8186869 2 23 [2,2,3,3,71,3203]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved3203.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved8312147 : {q : ℕ // q.Prime} :=
  ⟨8312147, pratt 8312147 2 23 [2,4156073]
    (cons_primes (by decide +kernel) (cons_primes (proved4156073.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved9133907 : {q : ℕ // q.Prime} :=
  ⟨9133907, pratt 9133907 2 24 [2,73,73,857]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved857.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved9519281 : {q : ℕ // q.Prime} :=
  ⟨9519281, pratt 9519281 3 24 [2,2,2,2,5,257,463]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved257.property) (cons_primes (proved463.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved9721687 : {q : ℕ // q.Prime} :=
  ⟨9721687, pratt 9721687 5 24 [2,3,13,23,5419]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved5419.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved9969173 : {q : ℕ // q.Prime} :=
  ⟨9969173, pratt 9969173 2 24 [2,2,73,34141]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved34141.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved11068667 : {q : ℕ // q.Prime} :=
  ⟨11068667, pratt 11068667 2 24 [2,7,17,46507]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved46507.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved11473223 : {q : ℕ // q.Prime} :=
  ⟨11473223, pratt 11473223 5 24 [2,5736611]
    (cons_primes (by decide +kernel) (cons_primes (proved5736611.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved11567147 : {q : ℕ // q.Prime} :=
  ⟨11567147, pratt 11567147 2 24 [2,307,18839]
    (cons_primes (by decide +kernel) (cons_primes (proved307.property) (cons_primes (proved18839.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved11618597 : {q : ℕ // q.Prime} :=
  ⟨11618597, pratt 11618597 2 24 [2,2,11,264059]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved264059.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved11709799 : {q : ℕ // q.Prime} :=
  ⟨11709799, pratt 11709799 3 24 [2,3,1951633]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1951633.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved15308911 : {q : ℕ // q.Prime} :=
  ⟨15308911, pratt 15308911 3 24 [2,3,3,5,170099]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved170099.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved16410767 : {q : ℕ // q.Prime} :=
  ⟨16410767, pratt 16410767 5 24 [2,2081,3943]
    (cons_primes (by decide +kernel) (cons_primes (proved2081.property) (cons_primes (proved3943.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved17179007 : {q : ℕ // q.Prime} :=
  ⟨17179007, pratt 17179007 5 25 [2,13,660731]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved660731.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved17270809 : {q : ℕ // q.Prime} :=
  ⟨17270809, pratt 17270809 7 25 [2,2,2,3,47,61,251]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved251.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved17614423 : {q : ℕ // q.Prime} :=
  ⟨17614423, pratt 17614423 3 25 [2,3,3,3,3,7,7,7,317]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved317.property) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved17884081 : {q : ℕ // q.Prime} :=
  ⟨17884081, pratt 17884081 7 25 [2,2,2,2,3,3,5,59,421]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved421.property) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved18006917 : {q : ℕ // q.Prime} :=
  ⟨18006917, pratt 18006917 2 25 [2,2,1579,2851]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1579.property) (cons_primes (proved2851.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved19589981 : {q : ℕ // q.Prime} :=
  ⟨19589981, pratt 19589981 2 25 [2,2,5,293,3343]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved293.property) (cons_primes (proved3343.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved20683391 : {q : ℕ // q.Prime} :=
  ⟨20683391, pratt 20683391 11 25 [2,5,7,7,13,17,191]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved20740297 : {q : ℕ // q.Prime} :=
  ⟨20740297, pratt 20740297 5 25 [2,2,2,3,23,37573]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved37573.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved21214847 : {q : ℕ // q.Prime} :=
  ⟨21214847, pratt 21214847 5 25 [2,113,93871]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved93871.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved22689409 : {q : ℕ // q.Prime} :=
  ⟨22689409, pratt 22689409 13 25 [2,2,2,2,2,2,2,3,7,23,367]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved367.property) empty_primes)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved23351267 : {q : ℕ // q.Prime} :=
  ⟨23351267, pratt 23351267 2 25 [2,19,179,3433]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved3433.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved23460433 : {q : ℕ // q.Prime} :=
  ⟨23460433, pratt 23460433 5 25 [2,2,2,2,3,488759]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved488759.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved24220799 : {q : ℕ // q.Prime} :=
  ⟨24220799, pratt 24220799 7 25 [2,7,7,59,59,71]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved26064319 : {q : ℕ // q.Prime} :=
  ⟨26064319, pratt 26064319 6 25 [2,3,7,620579]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved620579.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved32885453 : {q : ℕ // q.Prime} :=
  ⟨32885453, pratt 32885453 2 25 [2,2,37,222199]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved222199.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved34331189 : {q : ℕ // q.Prime} :=
  ⟨34331189, pratt 34331189 2 26 [2,2,79,108643]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved108643.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved35216257 : {q : ℕ // q.Prime} :=
  ⟨35216257, pratt 35216257 7 26 [2,2,2,2,2,2,2,3,293,313]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved293.property) (cons_primes (proved313.property) empty_primes))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved36807479 : {q : ℕ // q.Prime} :=
  ⟨36807479, pratt 36807479 11 26 [2,31,139,4271]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved4271.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved37026427 : {q : ℕ // q.Prime} :=
  ⟨37026427, pratt 37026427 5 26 [2,3,613,10067]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved613.property) (cons_primes (proved10067.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved37982047 : {q : ℕ // q.Prime} :=
  ⟨37982047, pratt 37982047 3 26 [2,3,17,73,5101]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved5101.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved43357141 : {q : ℕ // q.Prime} :=
  ⟨43357141, pratt 43357141 2 26 [2,2,3,3,3,5,17,4723]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved4723.property) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved46777229 : {q : ℕ // q.Prime} :=
  ⟨46777229, pratt 46777229 2 26 [2,2,41,285227]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved285227.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved52224517 : {q : ℕ // q.Prime} :=
  ⟨52224517, pratt 52224517 6 26 [2,2,3,3,109,13309]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved13309.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved55378339 : {q : ℕ // q.Prime} :=
  ⟨55378339, pratt 55378339 2 26 [2,3,31,173,1721]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1721.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved70986847 : {q : ℕ // q.Prime} :=
  ⟨70986847, pratt 70986847 6 27 [2,3,7,1231,1373]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1231.property) (cons_primes (proved1373.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved71210957 : {q : ℕ // q.Prime} :=
  ⟨71210957, pratt 71210957 2 27 [2,2,137,199,653]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved653.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved73388857 : {q : ℕ // q.Prime} :=
  ⟨73388857, pratt 73388857 5 27 [2,2,2,3,61,50129]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved50129.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved77364787 : {q : ℕ // q.Prime} :=
  ⟨77364787, pratt 77364787 3 27 [2,3,41,314491]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved314491.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved80848847 : {q : ℕ // q.Prime} :=
  ⟨80848847, pratt 80848847 5 27 [2,13,89,34939]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved34939.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved86144171 : {q : ℕ // q.Prime} :=
  ⟨86144171, pratt 86144171 2 27 [2,5,7,1230631]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1230631.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved103743049 : {q : ℕ // q.Prime} :=
  ⟨103743049, pratt 103743049 13 27 [2,2,2,3,53,81559]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved81559.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved106542563 : {q : ℕ // q.Prime} :=
  ⟨106542563, pratt 106542563 2 27 [2,7,7,43,131,193]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved106707493 : {q : ℕ // q.Prime} :=
  ⟨106707493, pratt 106707493 2 27 [2,2,3,3,2964097]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2964097.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved111167453 : {q : ℕ // q.Prime} :=
  ⟨111167453, pratt 111167453 3 27 [2,2,11,271,9323]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved271.property) (cons_primes (proved9323.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved121850149 : {q : ℕ // q.Prime} :=
  ⟨121850149, pratt 121850149 2 27 [2,2,3,7,373,3889]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved373.property) (cons_primes (proved3889.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved144055337 : {q : ℕ // q.Prime} :=
  ⟨144055337, pratt 144055337 3 28 [2,2,2,18006917]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved18006917.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved156650357 : {q : ℕ // q.Prime} :=
  ⟨156650357, pratt 156650357 2 28 [2,2,2341,16729]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2341.property) (cons_primes (proved16729.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved173231923 : {q : ℕ // q.Prime} :=
  ⟨173231923, pratt 173231923 2 28 [2,3,277,104231]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved277.property) (cons_primes (proved104231.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved205760297 : {q : ℕ // q.Prime} :=
  ⟨205760297, pratt 205760297 5 28 [2,2,2,7,3674291]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved3674291.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved212574563 : {q : ℕ // q.Prime} :=
  ⟨212574563, pratt 212574563 2 28 [2,17,911,6863]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved911.property) (cons_primes (proved6863.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved217593661 : {q : ℕ // q.Prime} :=
  ⟨217593661, pratt 217593661 2 28 [2,2,3,5,3626561]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved3626561.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved242480921 : {q : ℕ // q.Prime} :=
  ⟨242480921, pratt 242480921 13 28 [2,2,2,5,11,551093]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved551093.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved248111839 : {q : ℕ // q.Prime} :=
  ⟨248111839, pratt 248111839 6 28 [2,3,3,13,17,97,643]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved643.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved287835563 : {q : ℕ // q.Prime} :=
  ⟨287835563, pratt 287835563 2 29 [2,7,71,289573]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved289573.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved301157293 : {q : ℕ // q.Prime} :=
  ⟨301157293, pratt 301157293 2 29 [2,2,3,71,353471]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved353471.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved304598663 : {q : ℕ // q.Prime} :=
  ⟨304598663, pratt 304598663 5 29 [2,71,929,2309]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved929.property) (cons_primes (proved2309.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved306299393 : {q : ℕ // q.Prime} :=
  ⟨306299393, pratt 306299393 3 29 [2,2,2,2,2,2,2,2,2,7,7,29,421]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved421.property) empty_primes)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved308820557 : {q : ℕ // q.Prime} :=
  ⟨308820557, pratt 308820557 2 29 [2,2,11,11,638059]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved638059.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved327440609 : {q : ℕ // q.Prime} :=
  ⟨327440609, pratt 327440609 3 29 [2,2,2,2,2,11,930229]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved930229.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved331844753 : {q : ℕ // q.Prime} :=
  ⟨331844753, pratt 331844753 3 29 [2,2,2,2,20740297]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved20740297.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved373427731 : {q : ℕ // q.Prime} :=
  ⟨373427731, pratt 373427731 3 29 [2,3,3,5,13,319169]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved319169.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved399686941 : {q : ℕ // q.Prime} :=
  ⟨399686941, pratt 399686941 10 29 [2,2,3,3,3,5,740161]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved740161.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved414972197 : {q : ℕ // q.Prime} :=
  ⟨414972197, pratt 414972197 2 29 [2,2,103743049]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved103743049.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved437220557 : {q : ℕ // q.Prime} :=
  ⟨437220557, pratt 437220557 2 29 [2,2,41,71,37549]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved37549.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved480164723 : {q : ℕ // q.Prime} :=
  ⟨480164723, pratt 480164723 2 29 [2,3677,65293]
    (cons_primes (by decide +kernel) (cons_primes (proved3677.property) (cons_primes (proved65293.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved501392993 : {q : ℕ // q.Prime} :=
  ⟨501392993, pratt 501392993 3 29 [2,2,2,2,2,47,389,857]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved389.property) (cons_primes (proved857.property) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved575671127 : {q : ℕ // q.Prime} :=
  ⟨575671127, pratt 575671127 5 30 [2,287835563]
    (cons_primes (by decide +kernel) (cons_primes (proved287835563.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved579959929 : {q : ℕ // q.Prime} :=
  ⟨579959929, pratt 579959929 14 30 [2,2,2,3,3,8054999]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved8054999.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved614061691 : {q : ℕ // q.Prime} :=
  ⟨614061691, pratt 614061691 3 30 [2,3,5,11,11,139,1217]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1217.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved910014451 : {q : ℕ // q.Prime} :=
  ⟨910014451, pratt 910014451 3 30 [2,3,5,5,433,14011]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved433.property) (cons_primes (proved14011.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved926718073 : {q : ℕ // q.Prime} :=
  ⟨926718073, pratt 926718073 5 30 [2,2,2,3,7,5516179]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved5516179.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1017273559 : {q : ℕ // q.Prime} :=
  ⟨1017273559, pratt 1017273559 6 30 [2,3,7,24220799]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved24220799.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1030678799 : {q : ℕ // q.Prime} :=
  ⟨1030678799, pratt 1030678799 13 30 [2,181,2847179]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2847179.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1149225067 : {q : ℕ // q.Prime} :=
  ⟨1149225067, pratt 1149225067 2 31 [2,3,3,11,101,57467]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved57467.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1222638709 : {q : ℕ // q.Prime} :=
  ⟨1222638709, pratt 1222638709 7 31 [2,2,3,17,5993327]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved5993327.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1252501771 : {q : ℕ // q.Prime} :=
  ⟨1252501771, pratt 1252501771 3 31 [2,3,5,13,71,45233]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved45233.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1388057641 : {q : ℕ // q.Prime} :=
  ⟨1388057641, pratt 1388057641 23 31 [2,2,2,3,5,11567147]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved11567147.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1687725647 : {q : ℕ // q.Prime} :=
  ⟨1687725647, pratt 1687725647 5 31 [2,907,930389]
    (cons_primes (by decide +kernel) (cons_primes (proved907.property) (cons_primes (proved930389.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1720314641 : {q : ℕ // q.Prime} :=
  ⟨1720314641, pratt 1720314641 3 31 [2,2,2,2,5,11,727,2689]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved727.property) (cons_primes (proved2689.property) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1808532337 : {q : ℕ // q.Prime} :=
  ⟨1808532337, pratt 1808532337 5 31 [2,2,2,2,3,13,29,139,719]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved719.property) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2005817417 : {q : ℕ // q.Prime} :=
  ⟨2005817417, pratt 2005817417 3 31 [2,2,2,41,6115297]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved6115297.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2143259609 : {q : ℕ // q.Prime} :=
  ⟨2143259609, pratt 2143259609 3 31 [2,2,2,7,7,5467499]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved5467499.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2169507121 : {q : ℕ // q.Prime} :=
  ⟨2169507121, pratt 2169507121 21 32 [2,2,2,2,3,5,11,83,9901]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved9901.property) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2292083093 : {q : ℕ // q.Prime} :=
  ⟨2292083093, pratt 2292083093 2 32 [2,2,13,29,101,101,149]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2550894757 : {q : ℕ // q.Prime} :=
  ⟨2550894757, pratt 2550894757 2 32 [2,2,3,212574563]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved212574563.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2797798669 : {q : ℕ // q.Prime} :=
  ⟨2797798669, pratt 2797798669 2 32 [2,2,3,7,7,151,31511]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved31511.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3203543977 : {q : ℕ // q.Prime} :=
  ⟨3203543977, pratt 3203543977 5 32 [2,2,2,3,1163,114773]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1163.property) (cons_primes (proved114773.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3265394963 : {q : ℕ // q.Prime} :=
  ⟨3265394963, pratt 3265394963 2 32 [2,23,70986847]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved70986847.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3335023591 : {q : ℕ // q.Prime} :=
  ⟨3335023591, pratt 3335023591 6 32 [2,3,5,111167453]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved111167453.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3849865247 : {q : ℕ // q.Prime} :=
  ⟨3849865247, pratt 3849865247 5 32 [2,29,599,110813]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved599.property) (cons_primes (proved110813.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4323487799 : {q : ℕ // q.Prime} :=
  ⟨4323487799, pratt 4323487799 11 33 [2,7,308820557]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved308820557.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6266883269 : {q : ℕ // q.Prime} :=
  ⟨6266883269, pratt 6266883269 2 33 [2,2,73,97,97,2281]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2281.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6477173401 : {q : ℕ // q.Prime} :=
  ⟨6477173401, pratt 6477173401 21 33 [2,2,2,3,5,5,17,47,59,229]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved229.property) empty_primes))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6530789927 : {q : ℕ // q.Prime} :=
  ⟨6530789927, pratt 6530789927 5 33 [2,3265394963]
    (cons_primes (by decide +kernel) (cons_primes (proved3265394963.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6660019141 : {q : ℕ // q.Prime} :=
  ⟨6660019141, pratt 6660019141 2 33 [2,2,3,5,103,1077673]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1077673.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7614088907 : {q : ℕ // q.Prime} :=
  ⟨7614088907, pratt 7614088907 2 33 [2,67,4549,12491]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved4549.property) (cons_primes (proved12491.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved8772419993 : {q : ℕ // q.Prime} :=
  ⟨8772419993, pratt 8772419993 3 34 [2,2,2,7,156650357]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved156650357.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10126353883 : {q : ℕ // q.Prime} :=
  ⟨10126353883, pratt 10126353883 2 34 [2,3,1687725647]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1687725647.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10200107843 : {q : ℕ // q.Prime} :=
  ⟨10200107843, pratt 10200107843 2 34 [2,5743,888047]
    (cons_primes (by decide +kernel) (cons_primes (proved5743.property) (cons_primes (proved888047.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10688369033 : {q : ℕ // q.Prime} :=
  ⟨10688369033, pratt 10688369033 3 34 [2,2,2,11,67,1812817]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1812817.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10789277123 : {q : ℕ // q.Prime} :=
  ⟨10789277123, pratt 10789277123 2 34 [2,13,414972197]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved414972197.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10850315089 : {q : ℕ // q.Prime} :=
  ⟨10850315089, pratt 10850315089 7 34 [2,2,2,2,3,283,798757]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved283.property) (cons_primes (proved798757.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved12518093383 : {q : ℕ // q.Prime} :=
  ⟨12518093383, pratt 12518093383 6 34 [2,3,251,8312147]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved251.property) (cons_primes (proved8312147.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved13371089591 : {q : ℕ // q.Prime} :=
  ⟨13371089591, pratt 13371089591 13 34 [2,5,61,127,172597]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved172597.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved13849372969 : {q : ℕ // q.Prime} :=
  ⟨13849372969, pratt 13849372969 7 34 [2,2,2,3,20011,28837]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved20011.property) (cons_primes (proved28837.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved14972259551 : {q : ℕ // q.Prime} :=
  ⟨14972259551, pratt 14972259551 7 34 [2,5,5,17,17614423]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved17614423.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved15688411493 : {q : ℕ // q.Prime} :=
  ⟨15688411493, pratt 15688411493 2 34 [2,2,13,19,53,299603]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved299603.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved16044575777 : {q : ℕ // q.Prime} :=
  ⟨16044575777, pratt 16044575777 3 34 [2,2,2,2,2,501392993]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved501392993.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved19583429491 : {q : ℕ // q.Prime} :=
  ⟨19583429491, pratt 19583429491 3 35 [2,3,3,5,217593661]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved217593661.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved19653953087 : {q : ℕ // q.Prime} :=
  ⟨19653953087, pratt 19653953087 5 35 [2,2393,4106551]
    (cons_primes (by decide +kernel) (cons_primes (proved2393.property) (cons_primes (proved4106551.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved26742179183 : {q : ℕ // q.Prime} :=
  ⟨26742179183, pratt 26742179183 5 35 [2,13371089591]
    (cons_primes (by decide +kernel) (cons_primes (proved13371089591.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved28043064431 : {q : ℕ // q.Prime} :=
  ⟨28043064431, pratt 28043064431 7 35 [2,5,24391,114973]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved24391.property) (cons_primes (proved114973.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved31181422673 : {q : ℕ // q.Prime} :=
  ⟨31181422673, pratt 31181422673 3 35 [2,2,2,2,2113,922309]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2113.property) (cons_primes (proved922309.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved33482948327 : {q : ℕ // q.Prime} :=
  ⟨33482948327, pratt 33482948327 5 35 [2,23,53,149,92173]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved92173.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved43288509559 : {q : ℕ // q.Prime} :=
  ⟨43288509559, pratt 43288509559 7 36 [2,3,7,1030678799]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1030678799.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved64687556147 : {q : ℕ // q.Prime} :=
  ⟨64687556147, pratt 64687556147 2 36 [2,272183,118831]
    (cons_primes (by decide +kernel) (cons_primes (proved272183.property) (cons_primes (proved118831.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved69146561761 : {q : ℕ // q.Prime} :=
  ⟨69146561761, pratt 69146561761 22 37 [2,2,2,2,2,3,5,144055337]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved144055337.property) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved72473040097 : {q : ℕ // q.Prime} :=
  ⟨72473040097, pratt 72473040097 7 37 [2,2,2,2,2,3,6011,125591]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved6011.property) (cons_primes (proved125591.property) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved76659756469 : {q : ℕ // q.Prime} :=
  ⟨76659756469, pratt 76659756469 2 37 [2,2,3,17041,374879]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved17041.property) (cons_primes (proved374879.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved80930205401 : {q : ℕ // q.Prime} :=
  ⟨80930205401, pratt 80930205401 13 37 [2,2,2,5,5,11,43,855499]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved855499.property) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved90268294111 : {q : ℕ // q.Prime} :=
  ⟨90268294111, pratt 90268294111 6 37 [2,3,5,41,73388857]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved73388857.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved95932299271 : {q : ℕ // q.Prime} :=
  ⟨95932299271, pratt 95932299271 6 37 [2,3,5,631,5067739]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved631.property) (cons_primes (proved5067739.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved97705825417 : {q : ℕ // q.Prime} :=
  ⟨97705825417, pratt 97705825417 5 37 [2,2,2,3,3,19,19,127,29599]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved29599.property) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved102121518841 : {q : ℕ // q.Prime} :=
  ⟨102121518841, pratt 102121518841 14 37 [2,2,2,3,5,11,77364787]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved77364787.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved112312028681 : {q : ℕ // q.Prime} :=
  ⟨112312028681, pratt 112312028681 3 37 [2,2,2,5,157,17884081]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved17884081.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved149036872997 : {q : ℕ // q.Prime} :=
  ⟨149036872997, pratt 149036872997 2 38 [2,2,11,103,32885453]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved32885453.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved151892344607 : {q : ℕ // q.Prime} :=
  ⟨151892344607, pratt 151892344607 5 38 [2,22453,3382451]
    (cons_primes (by decide +kernel) (cons_primes (proved22453.property) (cons_primes (proved3382451.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved199895548487 : {q : ℕ // q.Prime} :=
  ⟨199895548487, pratt 199895548487 5 38 [2,93787,1065689]
    (cons_primes (by decide +kernel) (cons_primes (proved93787.property) (cons_primes (proved1065689.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved256847838823 : {q : ℕ // q.Prime} :=
  ⟨256847838823, pratt 256847838823 3 38 [2,3,3,43,331844753]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved331844753.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved323678313691 : {q : ℕ // q.Prime} :=
  ⟨323678313691, pratt 323678313691 3 39 [2,3,5,10789277123]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved10789277123.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved367756345531 : {q : ℕ // q.Prime} :=
  ⟨367756345531, pratt 367756345531 2 39 [2,3,3,3,5,7,37,37,89,1597]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1597.property) empty_primes))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved387962330201 : {q : ℕ // q.Prime} :=
  ⟨387962330201, pratt 387962330201 6 39 [2,2,2,5,5,23,61,241,5737]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved241.property) (cons_primes (proved5737.property) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved388125336883 : {q : ℕ // q.Prime} :=
  ⟨388125336883, pratt 388125336883 2 39 [2,3,64687556147]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved64687556147.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved398399125051 : {q : ℕ // q.Prime} :=
  ⟨398399125051, pratt 398399125051 2 39 [2,3,3,3,5,5,17,479,36241]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved479.property) (cons_primes (proved36241.property) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved406912593751 : {q : ℕ // q.Prime} :=
  ⟨406912593751, pratt 406912593751 3 39 [2,3,5,5,5,5,5,5,13,29,29,397]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved397.property) empty_primes))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved452345761171 : {q : ℕ // q.Prime} :=
  ⟨452345761171, pratt 452345761171 3 39 [2,3,3,3,3,3,3,3,5,20683391]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved20683391.property) empty_primes))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved521873325781 : {q : ℕ // q.Prime} :=
  ⟨521873325781, pratt 521873325781 2 39 [2,2,3,5,229,37982047]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved229.property) (cons_primes (proved37982047.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved726792736723 : {q : ℕ // q.Prime} :=
  ⟨726792736723, pratt 726792736723 2 40 [2,3,13,13,97,7389259]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved7389259.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved778064216441 : {q : ℕ // q.Prime} :=
  ⟨778064216441, pratt 778064216441 6 40 [2,2,2,5,7,7,17,23351267]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved23351267.property) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved786179138273 : {q : ℕ // q.Prime} :=
  ⟨786179138273, pratt 786179138273 3 40 [2,2,2,2,2,11,23,137,733,967]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved733.property) (cons_primes (proved967.property) empty_primes))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved861080723549 : {q : ℕ // q.Prime} :=
  ⟨861080723549, pratt 861080723549 2 40 [2,2,151,431,3307727]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved431.property) (cons_primes (proved3307727.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1444292705777 : {q : ℕ // q.Prime} :=
  ⟨1444292705777, pratt 1444292705777 3 41 [2,2,2,2,90268294111]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved90268294111.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1505786062987 : {q : ℕ // q.Prime} :=
  ⟨1505786062987, pratt 1505786062987 2 41 [2,3,3,61,173,7927109]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved7927109.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1558724887729 : {q : ℕ // q.Prime} :=
  ⟨1558724887729, pratt 1558724887729 17 41 [2,2,2,2,3,3,34031,318077]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved34031.property) (cons_primes (proved318077.property) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1623057471223 : {q : ℕ // q.Prime} :=
  ⟨1623057471223, pratt 1623057471223 5 41 [2,3,11,339211,72497]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved339211.property) (cons_primes (proved72497.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2686104379589 : {q : ℕ // q.Prime} :=
  ⟨2686104379589, pratt 2686104379589 2 42 [2,2,7,95932299271]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved95932299271.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5228343960193 : {q : ℕ // q.Prime} :=
  ⟨5228343960193, pratt 5228343960193 5 43 [2,2,2,2,2,2,2,3,3,3,1319,1146953]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1319.property) (cons_primes (proved1146953.property) empty_primes))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5503253967269 : {q : ℕ // q.Prime} :=
  ⟨5503253967269, pratt 5503253967269 2 43 [2,2,17,80930205401]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved80930205401.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5847706557281 : {q : ℕ // q.Prime} :=
  ⟨5847706557281, pratt 5847706557281 3 43 [2,2,2,2,2,5,7,223,317,73859]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved223.property) (cons_primes (proved317.property) (cons_primes (proved73859.property) empty_primes))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7139266052273 : {q : ℕ // q.Prime} :=
  ⟨7139266052273, pratt 7139266052273 3 43 [2,2,2,2,31,55721,258317]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved55721.property) (cons_primes (proved258317.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7190577462811 : {q : ℕ // q.Prime} :=
  ⟨7190577462811, pratt 7190577462811 38 43 [2,3,5,7,5153,6644837]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved5153.property) (cons_primes (proved6644837.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved8262246367589 : {q : ℕ // q.Prime} :=
  ⟨8262246367589, pratt 8262246367589 3 43 [2,2,67,97,599,530597]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved599.property) (cons_primes (proved530597.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10089820367153 : {q : ℕ // q.Prime} :=
  ⟨10089820367153, pratt 10089820367153 3 44 [2,2,2,2,59,10688369033]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved10688369033.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10490614175527 : {q : ℕ // q.Prime} :=
  ⟨10490614175527, pratt 10490614175527 10 44 [2,3,61,67,439,974497]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved439.property) (cons_primes (proved974497.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved13203554479883 : {q : ℕ // q.Prime} :=
  ⟨13203554479883, pratt 13203554479883 2 44 [2,13,827,614061691]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved827.property) (cons_primes (proved614061691.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved13864963978753 : {q : ℕ // q.Prime} :=
  ⟨13864963978753, pratt 13864963978753 5 44 [2,2,2,2,2,2,2,2,2,3,163,55378339]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved55378339.property) empty_primes))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved17433605367743 : {q : ℕ // q.Prime} :=
  ⟨17433605367743, pratt 17433605367743 5 44 [2,157,211,383,687031]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved211.property) (cons_primes (proved383.property) (cons_primes (proved687031.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved21314611683929 : {q : ℕ // q.Prime} :=
  ⟨21314611683929, pratt 21314611683929 3 45 [2,2,2,325439,8186869]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved325439.property) (cons_primes (proved8186869.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved22309178390633 : {q : ℕ // q.Prime} :=
  ⟨22309178390633, pratt 22309178390633 3 45 [2,2,2,7,61,6530789927]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved6530789927.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved27394809156667 : {q : ℕ // q.Prime} :=
  ⟨27394809156667, pratt 27394809156667 3 45 [2,3,3,3,7,72473040097]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved72473040097.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved34587862197619 : {q : ℕ // q.Prime} :=
  ⟨34587862197619, pratt 34587862197619 3 45 [2,3,59,97705825417]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved97705825417.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved35724810432763 : {q : ℕ // q.Prime} :=
  ⟨35724810432763, pratt 35724810432763 3 46 [2,3,3,11,157,1149225067]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1149225067.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved38522774910593 : {q : ℕ // q.Prime} :=
  ⟨38522774910593, pratt 38522774910593 3 46 [2,2,2,2,2,2,2,7,7,17,47,7687139]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved7687139.property) empty_primes))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved42718549062011 : {q : ℕ // q.Prime} :=
  ⟨42718549062011, pratt 42718549062011 6 46 [2,5,137,31181422673]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved31181422673.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved48383565013159 : {q : ℕ // q.Prime} :=
  ⟨48383565013159, pratt 48383565013159 15 46 [2,3,7927,1017273559]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved7927.property) (cons_primes (proved1017273559.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved62816901417191 : {q : ℕ // q.Prime} :=
  ⟨62816901417191, pratt 62816901417191 11 46 [2,5,17,24137,15308911]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved24137.property) (cons_primes (proved15308911.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved70642415361941 : {q : ℕ // q.Prime} :=
  ⟨70642415361941, pratt 70642415361941 2 47 [2,2,5,4937,8291,86291]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved4937.property) (cons_primes (proved8291.property) (cons_primes (proved86291.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved125633802834383 : {q : ℕ // q.Prime} :=
  ⟨125633802834383, pratt 125633802834383 5 47 [2,62816901417191]
    (cons_primes (by decide +kernel) (cons_primes (proved62816901417191.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved139871534965571 : {q : ℕ // q.Prime} :=
  ⟨139871534965571, pratt 139871534965571 2 47 [2,5,19,66509,11068667]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved66509.property) (cons_primes (proved11068667.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved141836075105051 : {q : ℕ // q.Prime} :=
  ⟨141836075105051, pratt 141836075105051 2 48 [2,5,5,1873,32507,46591]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1873.property) (cons_primes (proved32507.property) (cons_primes (proved46591.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved185142266062879 : {q : ℕ // q.Prime} :=
  ⟨185142266062879, pratt 185142266062879 3 48 [2,3,47,131,5527,906767]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved5527.property) (cons_primes (proved906767.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved237910206397909 : {q : ℕ // q.Prime} :=
  ⟨237910206397909, pratt 237910206397909 7 48 [2,2,3,11,1439,1252501771]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1439.property) (cons_primes (proved1252501771.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved258860788661197 : {q : ℕ // q.Prime} :=
  ⟨258860788661197, pratt 258860788661197 6 48 [2,2,3,3,7190577462811]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved7190577462811.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved269659405576049 : {q : ℕ // q.Prime} :=
  ⟨269659405576049, pratt 269659405576049 3 48 [2,2,2,2,9319,1808532337]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved9319.property) (cons_primes (proved1808532337.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved354321386643229 : {q : ℕ // q.Prime} :=
  ⟨354321386643229, pratt 354321386643229 2 49 [2,2,3,139,2393,3833,23159]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2393.property) (cons_primes (proved3833.property) (cons_primes (proved23159.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved394008741910559 : {q : ℕ // q.Prime} :=
  ⟨394008741910559, pratt 394008741910559 17 49 [2,1297,151892344607]
    (cons_primes (by decide +kernel) (cons_primes (proved1297.property) (cons_primes (proved151892344607.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved471903954602719 : {q : ℕ // q.Prime} :=
  ⟨471903954602719, pratt 471903954602719 6 49 [2,3,11,1153,1259,4925549]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1153.property) (cons_primes (proved1259.property) (cons_primes (proved4925549.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved700851501899147 : {q : ℕ // q.Prime} :=
  ⟨700851501899147, pratt 700851501899147 2 50 [2,13,499,787,1217,56401]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved499.property) (cons_primes (proved787.property) (cons_primes (proved1217.property) (cons_primes (proved56401.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved738245712669743 : {q : ℕ // q.Prime} :=
  ⟨738245712669743, pratt 738245712669743 5 50 [2,9969173,37026427]
    (cons_primes (by decide +kernel) (cons_primes (proved9969173.property) (cons_primes (proved37026427.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1010340181129337 : {q : ℕ // q.Prime} :=
  ⟨1010340181129337, pratt 1010340181129337 3 50 [2,2,2,317,398399125051]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved317.property) (cons_primes (proved398399125051.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1056284358390641 : {q : ℕ // q.Prime} :=
  ⟨1056284358390641, pratt 1056284358390641 3 50 [2,2,2,2,5,13203554479883]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved13203554479883.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1388057389754953 : {q : ℕ // q.Prime} :=
  ⟨1388057389754953, pratt 1388057389754953 5 51 [2,2,2,3,7,8262246367589]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved8262246367589.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1476491425339487 : {q : ℕ // q.Prime} :=
  ⟨1476491425339487, pratt 1476491425339487 5 51 [2,738245712669743]
    (cons_primes (by decide +kernel) (cons_primes (proved738245712669743.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1649800203478951 : {q : ℕ // q.Prime} :=
  ⟨1649800203478951, pratt 1649800203478951 3 51 [2,3,5,5,173,367,173231923]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved367.property) (cons_primes (proved173231923.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1702032901260613 : {q : ℕ // q.Prime} :=
  ⟨1702032901260613, pratt 1702032901260613 6 51 [2,2,3,141836075105051]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved141836075105051.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1786489862993747 : {q : ℕ // q.Prime} :=
  ⟨1786489862993747, pratt 1786489862993747 2 51 [2,307,493291,5898329]
    (cons_primes (by decide +kernel) (cons_primes (proved307.property) (cons_primes (proved493291.property) (cons_primes (proved5898329.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1887615818410877 : {q : ℕ // q.Prime} :=
  ⟨1887615818410877, pratt 1887615818410877 2 51 [2,2,471903954602719]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved471903954602719.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved2112568716781283 : {q : ℕ // q.Prime} :=
  ⟨2112568716781283, pratt 2112568716781283 2 51 [2,1056284358390641]
    (cons_primes (by decide +kernel) (cons_primes (proved1056284358390641.property) empty_primes))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3418572367731617 : {q : ℕ // q.Prime} :=
  ⟨3418572367731617, pratt 3418572367731617 3 52 [2,2,2,2,2,59,105401,17179007]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved105401.property) (cons_primes (proved17179007.property) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3726278964902357 : {q : ℕ // q.Prime} :=
  ⟨3726278964902357, pratt 3726278964902357 2 52 [2,2,1321,371587,1897807]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1321.property) (cons_primes (proved371587.property) (cons_primes (proved1897807.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4374677175211159 : {q : ℕ // q.Prime} :=
  ⟨4374677175211159, pratt 4374677175211159 3 52 [2,3,218623,3335023591]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved218623.property) (cons_primes (proved3335023591.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5093689086139987 : {q : ℕ // q.Prime} :=
  ⟨5093689086139987, pratt 5093689086139987 2 53 [2,3,3,3,31,37,41,2005817417]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2005817417.property) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5645280348415319 : {q : ℕ // q.Prime} :=
  ⟨5645280348415319, pratt 5645280348415319 17 53 [2,13,53,467,8772419993]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved467.property) (cons_primes (proved8772419993.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved5988142003027753 : {q : ℕ // q.Prime} :=
  ⟨5988142003027753, pratt 5988142003027753 5 53 [2,2,2,3,3,3,19,379,3849865247]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved379.property) (cons_primes (proved3849865247.property) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7518464634913937 : {q : ℕ // q.Prime} :=
  ⟨7518464634913937, pratt 7518464634913937 3 53 [2,2,2,2,11,42718549062011]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved42718549062011.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved9338978532096971 : {q : ℕ // q.Prime} :=
  ⟨9338978532096971, pratt 9338978532096971 2 54 [2,5,37,109,20183,11473223]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved20183.property) (cons_primes (proved11473223.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved9870522649770527 : {q : ℕ // q.Prime} :=
  ⟨9870522649770527, pratt 9870522649770527 5 54 [2,6343,778064216441]
    (cons_primes (by decide +kernel) (cons_primes (proved6343.property) (cons_primes (proved778064216441.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10257995463326977 : {q : ℕ // q.Prime} :=
  ⟨10257995463326977, pratt 10257995463326977 5 54 [2,2,2,2,2,2,2,2,3,83,1117433,144013]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1117433.property) (cons_primes (proved144013.property) empty_primes))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10693170936279427 : {q : ℕ // q.Prime} :=
  ⟨10693170936279427, pratt 10693170936279427 2 54 [2,3,7,7415977,34331189]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved7415977.property) (cons_primes (proved34331189.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved13213310659503893 : {q : ℕ // q.Prime} :=
  ⟨13213310659503893, pratt 13213310659503893 2 54 [2,2,7,31,37,941,437220557]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved941.property) (cons_primes (proved437220557.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved13796502855737291 : {q : ℕ // q.Prime} :=
  ⟨13796502855737291, pratt 13796502855737291 2 54 [2,5,13,13,5417,24517,61469]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved5417.property) (cons_primes (proved24517.property) (cons_primes (proved61469.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved13978482587704639 : {q : ℕ // q.Prime} :=
  ⟨13978482587704639, pratt 13978482587704639 11 54 [2,3,3,3,258860788661197]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved258860788661197.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved19189972654752001 : {q : ℕ // q.Prime} :=
  ⟨19189972654752001, pratt 19189972654752001 13 55 [2,2,2,2,2,2,2,2,3,5,5,5,199895548487]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved199895548487.property) empty_primes)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved20424394815127357 : {q : ℕ // q.Prime} :=
  ⟨20424394815127357, pratt 20424394815127357 2 55 [2,2,3,1702032901260613]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1702032901260613.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved20450880571177711 : {q : ℕ // q.Prime} :=
  ⟨20450880571177711, pratt 20450880571177711 3 55 [2,3,3,3,5,34913,2169507121]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved34913.property) (cons_primes (proved2169507121.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved25960739414564033 : {q : ℕ // q.Prime} :=
  ⟨25960739414564033, pratt 25960739414564033 3 55 [2,2,2,2,2,2,13,13,383,6266883269]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved383.property) (cons_primes (proved6266883269.property) empty_primes))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved28511908973683367 : {q : ℕ // q.Prime} :=
  ⟨28511908973683367, pratt 28511908973683367 5 55 [2,7,11,185142266062879]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved185142266062879.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved36567777395425457 : {q : ℕ // q.Prime} :=
  ⟨36567777395425457, pratt 36567777395425457 3 56 [2,2,2,2,43,137,387962330201]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved387962330201.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved74107544377413277 : {q : ℕ // q.Prime} :=
  ⟨74107544377413277, pratt 74107544377413277 5 57 [2,2,3,3,17,37799,3203543977]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved37799.property) (cons_primes (proved3203543977.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved92493174561607361 : {q : ℕ // q.Prime} :=
  ⟨92493174561607361, pratt 92493174561607361 3 57 [2,2,2,2,2,2,5,773,32183,11618597]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved773.property) (cons_primes (proved32183.property) (cons_primes (proved11618597.property) empty_primes))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved174669408718407599 : {q : ℕ // q.Prime} :=
  ⟨174669408718407599, pratt 174669408718407599 37 58 [2,15263,27809,205760297]
    (cons_primes (by decide +kernel) (cons_primes (proved15263.property) (cons_primes (proved27809.property) (cons_primes (proved205760297.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved256626406006851599 : {q : ℕ // q.Prime} :=
  ⟨256626406006851599, pratt 256626406006851599 11 58 [2,127,1010340181129337]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1010340181129337.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved331446787911075799 : {q : ℕ // q.Prime} :=
  ⟨331446787911075799, pratt 331446787911075799 7 59 [2,3,3,3,3,3,13,263,35027,5694761]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved263.property) (cons_primes (proved35027.property) (cons_primes (proved5694761.property) empty_primes))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved443098721235743843 : {q : ℕ // q.Prime} :=
  ⟨443098721235743843, pratt 443098721235743843 2 59 [2,3019,152833,480164723]
    (cons_primes (by decide +kernel) (cons_primes (proved3019.property) (cons_primes (proved152833.property) (cons_primes (proved480164723.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved647452221931251533 : {q : ℕ // q.Prime} :=
  ⟨647452221931251533, pratt 647452221931251533 2 60 [2,2,37,4374677175211159]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved4374677175211159.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved741309633315767543 : {q : ℕ // q.Prime} :=
  ⟨741309633315767543, pratt 741309633315767543 5 60 [2,13,28511908973683367]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved28511908973683367.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1080716008929241169 : {q : ℕ // q.Prime} :=
  ⟨1080716008929241169, pratt 1080716008929241169 3 60 [2,2,2,2,11,19,421,2549,301157293]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved421.property) (cons_primes (proved2549.property) (cons_primes (proved301157293.property) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1769099251178409911 : {q : ℕ // q.Prime} :=
  ⟨1769099251178409911, pratt 1769099251178409911 13 61 [2,5,449,394008741910559]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved449.property) (cons_primes (proved394008741910559.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1854102827354955269 : {q : ℕ // q.Prime} :=
  ⟨1854102827354955269, pratt 1854102827354955269 2 61 [2,2,7,13,5093689086139987]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved5093689086139987.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3500073816017497781 : {q : ℕ // q.Prime} :=
  ⟨3500073816017497781, pratt 3500073816017497781 2 62 [2,2,5,31,5645280348415319]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved5645280348415319.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4447857799894605259 : {q : ℕ // q.Prime} :=
  ⟨4447857799894605259, pratt 4447857799894605259 3 62 [2,3,741309633315767543]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved741309633315767543.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved4532165553518751233 : {q : ℕ // q.Prime} :=
  ⟨4532165553518751233, pratt 4532165553518751233 3 62 [2,2,2,2,2,2,2,2,2,7,7,53,421,20899,387397]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved421.property) (cons_primes (proved20899.property) (cons_primes (proved387397.property) empty_primes)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved6296999683423465789 : {q : ℕ // q.Prime} :=
  ⟨6296999683423465789, pratt 6296999683423465789 7 63 [2,2,3,1481,354321386643229]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1481.property) (cons_primes (proved354321386643229.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7052319827549272907 : {q : ℕ // q.Prime} :=
  ⟨7052319827549272907, pratt 7052319827549272907 2 63 [2,7,67,7518464634913937]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved7518464634913937.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved7795645868999447441 : {q : ℕ // q.Prime} :=
  ⟨7795645868999447441, pratt 7795645868999447441 3 63 [2,2,2,2,5,353,383,27653,26064319]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved353.property) (cons_primes (proved383.property) (cons_primes (proved27653.property) (cons_primes (proved26064319.property) empty_primes)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved9213996184376013649 : {q : ℕ // q.Prime} :=
  ⟨9213996184376013649, pratt 9213996184376013649 7 63 [2,2,2,2,3,3,739,19583,54133,81677]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved739.property) (cons_primes (proved19583.property) (cons_primes (proved54133.property) (cons_primes (proved81677.property) empty_primes))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved13916663389683158779 : {q : ℕ // q.Prime} :=
  ⟨13916663389683158779, pratt 13916663389683158779 2 64 [2,3,3,557,1388057389754953]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved557.property) (cons_primes (proved1388057389754953.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved15747799557031156787 : {q : ℕ // q.Prime} :=
  ⟨15747799557031156787, pratt 15747799557031156787 2 64 [2,17,3593,1209931,106542563]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved3593.property) (cons_primes (proved1209931.property) (cons_primes (proved106542563.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved16462525709392631369 : {q : ℕ // q.Prime} :=
  ⟨16462525709392631369, pratt 16462525709392631369 3 64 [2,2,2,23,173,1688443,306299393]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1688443.property) (cons_primes (proved306299393.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved18812499065377059947 : {q : ℕ // q.Prime} :=
  ⟨18812499065377059947, pratt 18812499065377059947 2 65 [2,133153,70642415361941]
    (cons_primes (by decide +kernel) (cons_primes (proved133153.property) (cons_primes (proved70642415361941.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved25187998733693863157 : {q : ℕ // q.Prime} :=
  ⟨25187998733693863157, pratt 25187998733693863157 2 65 [2,2,6296999683423465789]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved6296999683423465789.property) empty_primes)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved31725158874631257197 : {q : ℕ // q.Prime} :=
  ⟨31725158874631257197, pratt 31725158874631257197 2 65 [2,2,7,926718073,1222638709]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved926718073.property) (cons_primes (proved1222638709.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved31970494442816833667 : {q : ℕ // q.Prime} :=
  ⟨31970494442816833667, pratt 31970494442816833667 2 65 [2,7,7,17,19189972654752001]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved19189972654752001.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved54898131582958457753 : {q : ℕ // q.Prime} :=
  ⟨54898131582958457753, pratt 54898131582958457753 3 66 [2,2,2,7,7,4049,34587862197619]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved4049.property) (cons_primes (proved34587862197619.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved120716492006693545211 : {q : ℕ // q.Prime} :=
  ⟨120716492006693545211, pratt 120716492006693545211 2 67 [2,5,1223,9870522649770527]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1223.property) (cons_primes (proved9870522649770527.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved131428332559419616433 : {q : ℕ // q.Prime} :=
  ⟨131428332559419616433, pratt 131428332559419616433 3 67 [2,2,2,2,15287,80681,6660019141]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved15287.property) (cons_primes (proved80681.property) (cons_primes (proved6660019141.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved205791101965868538727 : {q : ℕ // q.Prime} :=
  ⟨205791101965868538727, pratt 205791101965868538727 6 68 [2,3,3,139,179,1789,256847838823]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1789.property) (cons_primes (proved256847838823.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved222076112122418599373 : {q : ℕ // q.Prime} :=
  ⟨222076112122418599373, pratt 222076112122418599373 2 68 [2,2,89,12893,48383565013159]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved12893.property) (cons_primes (proved48383565013159.property) empty_primes)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1392179491367011446139 : {q : ℕ // q.Prime} :=
  ⟨1392179491367011446139, pratt 1392179491367011446139 2 71 [2,3,3,3,13,11677,12263,13849372969]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved11677.property) (cons_primes (proved12263.property) (cons_primes (proved13849372969.property) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved1554532784856914371781 : {q : ℕ // q.Prime} :=
  ⟨1554532784856914371781, pratt 1554532784856914371781 7 71 [2,2,5,17,23,97,1361,1505786062987]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved1361.property) (cons_primes (proved1505786062987.property) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved10881729493746232432889 : {q : ℕ // q.Prime} :=
  ⟨10881729493746232432889, pratt 10881729493746232432889 3 74 [2,2,2,3229,15377,27394809156667]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved3229.property) (cons_primes (proved15377.property) (cons_primes (proved27394809156667.property) empty_primes))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved76172106456223627024361 : {q : ℕ // q.Prime} :=
  ⟨76172106456223627024361, pratt 76172106456223627024361 3 77 [2,2,2,5,59,2309,13978482587704639]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2309.property) (cons_primes (proved13978482587704639.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved427311279442251388907927 : {q : ℕ // q.Prime} :=
  ⟨427311279442251388907927, pratt 427311279442251388907927 5 79 [2,7,2854367,10693170936279427]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved2854367.property) (cons_primes (proved10693170936279427.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved533204745193565383825361 : {q : ℕ // q.Prime} :=
  ⟨533204745193565383825361, pratt 533204745193565383825361 3 79 [2,2,2,2,5,14669,21317,21314611683929]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved14669.property) (cons_primes (proved21317.property) (cons_primes (proved21314611683929.property) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved3732433216354863546633641 : {q : ℕ // q.Prime} :=
  ⟨3732433216354863546633641, pratt 3732433216354863546633641 6 82 [2,2,2,5,13,97,167,443098721235743843]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved443098721235743843.property) empty_primes))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved26127032514484044826424369 : {q : ℕ // q.Prime} :=
  ⟨26127032514484044826424369, pratt 26127032514484044826424369 3 85 [2,2,2,2,11,10667,13916663389683158779]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved10667.property) (cons_primes (proved13916663389683158779.property) empty_primes)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def proved182889227601283594452592757 : {q : ℕ // q.Prime} :=
  ⟨182889227601283594452592757, pratt 182889227601283594452592757 2 88 [2,2,107,427311279442251388907927]
    (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved427311279442251388907927.property) empty_primes))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def cycle1 : {z : ℕ // GoodZero z 1} :=
  ⟨16, by
    have h0 : Node 3 17 0 := restart initial (by decide)
    have h1 : Node 6 10 0 :=
      move 3 17 125 2 5 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 17 125 2 (by decide +kernel))
    exact finish 6 10 101 h1 (by decide) (by decide) (by decide +kernel)⟩

private def cycle2 : {z : ℕ // GoodZero z 2} :=
  ⟨76, by
    have h0 : Node 17 101 1 := restart cycle1.property (by decide)
    have h1 : Node 26 62 1 :=
      move 17 101 713 8 31 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 101 713 8 (by decide +kernel))
    have h2 : Node 37 39 1 :=
      move 26 62 533 10 13 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 62 533 10 (by decide +kernel))
    exact finish 37 39 461 h2 (by decide) (by decide) (proved461.property)⟩

private def cycle3 : {z : ℕ // GoodZero z 3} :=
  ⟨466, by
    have h0 : Node 77 461 2 := restart cycle2.property (by decide)
    have h1 : Node 112 366 2 :=
      move 77 461 3233 34 61 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 461 3233 34 (by decide +kernel))
    have h2 : Node 115 351 2 :=
      move 112 366 2873 2 13 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 366 2873 2 (by decide +kernel))
    exact finish 115 351 2801 h2 (by decide) (by decide) (proved2801.property)⟩

private def cycle4 : {z : ℕ // GoodZero z 4} :=
  ⟨3258, by
    have h0 : Node 467 2801 3 := restart cycle3.property (by decide)
    have h1 : Node 475 2783 3 :=
      move 467 2801 19613 7 11 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 2801 19613 7 (by decide +kernel))
    exact finish 475 2783 19553 h1 (by decide) (by decide) (proved19553.property)⟩

private def cycle5 : {z : ℕ // GoodZero z 5} :=
  ⟨22774, by
    have h0 : Node 3259 19553 4 := restart cycle4.property (by decide)
    have h1 : Node 3261 19539 4 :=
      move 3259 19553 136877 1 13 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 19553 136877 1 (by decide +kernel))
    have h2 : Node 3266 19530 4 :=
      move 3261 19539 136805 4 5 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 19539 136805 4 (by decide +kernel))
    have h3 : Node 3270 19504 4 :=
      move 3266 19530 136781 3 23 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 19530 136781 3 (by decide +kernel))
    exact finish 3270 19504 136649 h3 (by decide) (by decide) (proved136649.property)⟩

private def cycle6 : {z : ℕ // GoodZero z 6} :=
  ⟨159306, by
    have h0 : Node 22775 136649 5 := restart cycle5.property (by decide)
    have h1 : Node 22783 136631 5 :=
      move 22775 136649 956549 7 11 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 136649 956549 7 (by decide +kernel))
    have h2 : Node 22803 136571 5 :=
      move 22783 136631 956489 19 41 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 136631 956489 19 (by decide +kernel))
    have h3 : Node 22805 136563 5 :=
      move 22803 136571 956249 1 7 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 136571 956249 1 (by decide +kernel))
    have h4 : Node 22816 136534 5 :=
      move 22805 136563 956213 10 19 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 136563 956213 10 (by decide +kernel))
    have h5 : Node 22821 136525 5 :=
      move 22816 136534 956105 4 5 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 136534 956105 4 (by decide +kernel))
    have h6 : Node 22826 136514 5 :=
      move 22821 136525 956081 4 7 h5 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 136525 956081 4 (by decide +kernel))
    have h7 : Node 22831 136505 5 :=
      move 22826 136514 956045 4 5 h6 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 136514 956045 4 (by decide +kernel))
    have h8 : Node 22838 136488 5 :=
      move 22831 136505 956021 6 11 h7 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 136505 956021 6 (by decide +kernel))
    have h9 : Node 22851 136459 5 :=
      move 22838 136488 955961 12 17 h8 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 136488 955961 12 (by decide +kernel))
    have h10 : Node 22856 136450 5 :=
      move 22851 136459 955865 4 5 h9 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 136459 955865 4 (by decide +kernel))
    exact finish 22856 136450 955841 h10 (by decide) (by decide) (proved955841.property)⟩

private def cycle7 : {z : ℕ // GoodZero z 7} :=
  ⟨1114124, by
    have h0 : Node 159307 955841 6 := restart cycle6.property (by decide)
    have h1 : Node 159315 955823 6 :=
      move 159307 955841 6690893 7 11 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 955841 6690893 7 (by decide +kernel))
    have h2 : Node 159407 955023 6 :=
      move 159315 955823 6690833 91 709 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 955823 6690833 91 [709,9437] (by decide) (by decide +kernel)
          (cons_primes (proved709.property) (cons_primes (proved9437.property) empty_primes)) (by decide +kernel))
    have h3 : Node 159411 955015 6 :=
      move 159407 955023 6686585 3 5 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 955023 6686585 3 (by decide +kernel))
    have h4 : Node 159417 955003 6 :=
      move 159411 955015 6686561 5 7 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 955015 6686561 5 (by decide +kernel))
    have h5 : Node 159421 954975 6 :=
      move 159417 955003 6686525 3 25 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 955003 6686525 3 (by decide +kernel))
    have h6 : Node 159427 954933 6 :=
      move 159421 954975 6686381 5 37 h5 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 954975 6686381 5 (by decide +kernel))
    have h7 : Node 159431 954925 6 :=
      move 159427 954933 6686165 3 5 h6 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 954933 6686165 3 (by decide +kernel))
    have h8 : Node 159436 954910 6 :=
      move 159431 954925 6686141 4 11 h7 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 954925 6686141 4 (by decide +kernel))
    have h9 : Node 159445 954883 6 :=
      move 159436 954910 6686081 8 19 h8 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 954910 6686081 8 (by decide +kernel))
    have h10 : Node 159452 954870 6 :=
      move 159445 954883 6685973 6 7 h9 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 954883 6685973 6 (by decide +kernel))
    have h11 : Node 159464 954822 6 :=
      move 159452 954870 6685937 11 37 h10 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 954870 6685937 11 (by decide +kernel))
    have h12 : Node 159466 954814 6 :=
      move 159464 954822 6685721 1 7 h11 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 954822 6685721 1 (by decide +kernel))
    have h13 : Node 159471 954805 6 :=
      move 159466 954814 6685685 4 5 h12 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 954814 6685685 4 (by decide +kernel))
    have h14 : Node 159491 954659 6 :=
      move 159471 954805 6685661 19 127 h13 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 954805 6685661 19 (by decide +kernel))
    have h15 : Node 159496 954650 6 :=
      move 159491 954659 6684905 4 5 h14 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 954659 6684905 4 (by decide +kernel))
    have h16 : Node 159501 954639 6 :=
      move 159496 954650 6684881 4 7 h15 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 954650 6684881 4 (by decide +kernel))
    have h17 : Node 159506 954630 6 :=
      move 159501 954639 6684845 4 5 h16 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 954639 6684845 4 (by decide +kernel))
    have h18 : Node 159508 954616 6 :=
      move 159506 954630 6684821 1 13 h17 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 954630 6684821 1 (by decide +kernel))
    exact finish 159508 954616 6684749 h18 (by decide) (by decide) (proved6684749.property)⟩

private def cycle8 : {z : ℕ // GoodZero z 8} :=
  ⟨7796204, by
    have h0 : Node 1114125 6684749 7 := restart cycle7.property (by decide)
    have h1 : Node 1116033 6680171 7 :=
      move 1114125 6684749 46793249 1907 2671 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 6684749 46793249 1907 [2671,17519] (by decide) (by decide +kernel)
          (cons_primes (proved2671.property) (cons_primes (proved17519.property) empty_primes)) (by decide +kernel))
    exact finish 1116033 6680171 46777229 h1 (by decide) (by decide) (proved46777229.property)⟩

private def cycle9 : {z : ℕ // GoodZero z 9} :=
  ⟨54573434, by
    have h0 : Node 7796205 46777229 8 := restart cycle8.property (by decide)
    exact finish 7796205 46777229 327440609 h0 (by decide) (by decide) (proved327440609.property)⟩

private def cycle10 : {z : ℕ // GoodZero z 10} :=
  ⟨382013848, by
    have h0 : Node 54573435 327440609 9 := restart cycle9.property (by decide)
    have h1 : Node 54573461 327440403 9 :=
      move 54573435 327440609 2292084269 25 181 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 327440609 2292084269 25 (by decide +kernel))
    have h2 : Node 54573466 327440388 9 :=
      move 54573461 327440403 2292083189 4 11 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 327440403 2292083189 4 (by decide +kernel))
    have h3 : Node 54573469 327440379 9 :=
      move 54573466 327440388 2292083129 2 7 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 327440388 2292083129 2 (by decide +kernel))
    exact finish 54573469 327440379 2292083093 h3 (by decide) (by decide) (proved2292083093.property)⟩

private def cycle11 : {z : ℕ // GoodZero z 11} :=
  ⟨2674095962, by
    have h0 : Node 382013849 2292083093 10 := restart cycle10.property (by decide)
    have h1 : Node 382013851 2292083079 10 :=
      move 382013849 2292083093 16044581657 1 13 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 2292083093 16044581657 1 (by decide +kernel))
    have h2 : Node 382013856 2292083070 10 :=
      move 382013851 2292083079 16044581585 4 5 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 2292083079 16044581585 4 (by decide +kernel))
    have h3 : Node 382014245 2292081753 10 :=
      move 382013856 2292083070 16044581561 388 929 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 2292083070 16044581561 388 [929,17270809] (by decide) (by decide +kernel)
          (cons_primes (proved929.property) (cons_primes (proved17270809.property) empty_primes)) (by decide +kernel))
    have h4 : Node 382014264 2292081698 10 :=
      move 382014245 2292081753 16044575993 18 37 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 2292081753 16044575993 18 (by decide +kernel))
    exact finish 382014264 2292081698 16044575777 h4 (by decide) (by decide) (proved16044575777.property)⟩

private def cycle12 : {z : ℕ // GoodZero z 12} :=
  ⟨18718671446, by
    have h0 : Node 2674095963 16044575777 11 := restart cycle11.property (by decide)
    have h1 : Node 2674095966 16044575770 11 :=
      move 2674095963 16044575777 112312030445 2 5 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 16044575777 112312030445 2 (by decide +kernel))
    have h2 : Node 2674096083 16044575373 11 :=
      move 2674095966 16044575770 112312030421 116 281 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 16044575770 112312030421 116 [281,399686941] (by decide) (by decide +kernel)
          (cons_primes (proved281.property) (cons_primes (proved399686941.property) empty_primes)) (by decide +kernel))
    have h3 : Node 2674096086 16044575360 11 :=
      move 2674096083 16044575373 112312028741 2 11 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 16044575373 112312028741 2 (by decide +kernel))
    exact finish 2674096086 16044575360 112312028681 h3 (by decide) (by decide) (proved112312028681.property)⟩

private def cycle13 : {z : ℕ // GoodZero z 13} :=
  ⟨131029856378, by
    have h0 : Node 18718671447 112312028681 12 := restart cycle12.property (by decide)
    have h1 : Node 18718671567 112312027723 12 :=
      move 18718671447 112312028681 786184200773 119 839 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 112312028681 786184200773 119 [839,1327,706141] (by decide) (by decide +kernel)
          (cons_primes (proved839.property) (cons_primes (proved1327.property) (cons_primes (proved706141.property) empty_primes))) (by decide +kernel))
    have h2 : Node 18718671571 112312027715 12 :=
      move 18718671567 112312027723 786184195745 3 5 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112312027723 786184195745 3 (by decide +kernel))
    have h3 : Node 18718671632 112312027566 12 :=
      move 18718671571 112312027715 786184195721 60 89 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112312027715 786184195721 60 (by decide +kernel))
    have h4 : Node 18718671647 112312027535 12 :=
      move 18718671632 112312027566 786184195193 14 17 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112312027566 786184195193 14 (by decide +kernel))
    have h5 : Node 18718671649 112312027527 12 :=
      move 18718671647 112312027535 786184195097 1 7 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112312027535 786184195097 1 (by decide +kernel))
    have h6 : Node 18718700085 112311931953 12 :=
      move 18718671649 112312027527 786184195061 28435 67139 h5 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 112312027527 786184195061 28435 [67139,11709799] (by decide) (by decide +kernel)
          (cons_primes (proved67139.property) (cons_primes (proved11709799.property) empty_primes)) (by decide +kernel))
    have h7 : Node 18718700090 112311931942 12 :=
      move 18718700085 112311931953 786183792233 4 7 h6 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311931953 786183792233 4 (by decide +kernel))
    have h8 : Node 18718700138 112311931822 12 :=
      move 18718700090 112311931942 786183792197 47 73 h7 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311931942 786183792197 47 (by decide +kernel))
    have h9 : Node 18718700141 112311931815 12 :=
      move 18718700138 112311931822 786183791765 2 5 h8 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311931822 786183791765 2 (by decide +kernel))
    have h10 : Node 18718700142 112311931712 12 :=
      move 18718700141 112311931815 786183791741 0 103 h9 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311931815 786183791741 0 (by decide +kernel))
    have h11 : Node 18718700145 112311931699 12 :=
      move 18718700142 112311931712 786183791129 2 11 h10 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311931712 786183791129 2 (by decide +kernel))
    have h12 : Node 18718700156 112311931672 12 :=
      move 18718700145 112311931699 786183791069 10 17 h11 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311931699 786183791069 10 (by decide +kernel))
    have h13 : Node 18718700160 112311931662 12 :=
      move 18718700156 112311931672 786183790973 3 7 h12 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311931672 786183790973 3 (by decide +kernel))
    have h14 : Node 18718700273 112311931093 12 :=
      move 18718700160 112311931662 786183790937 112 457 h13 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 112311931662 786183790937 112 [457,1720314641] (by decide) (by decide +kernel)
          (cons_primes (proved457.property) (cons_primes (proved1720314641.property) empty_primes)) (by decide +kernel))
    have h15 : Node 18718700279 112311931081 12 :=
      move 18718700273 112311931093 786183788201 5 7 h14 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311931093 786183788201 5 (by decide +kernel))
    have h16 : Node 18718700281 112311931075 12 :=
      move 18718700279 112311931081 786183788165 1 5 h15 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311931081 786183788165 1 (by decide +kernel))
    have h17 : Node 18718700359 112311912921 12 :=
      move 18718700281 112311931075 786183788141 77 18077 h16 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 112311931075 786183788141 77 [821,18077,52973] (by decide) (by decide +kernel)
          (cons_primes (proved821.property) (cons_primes (proved18077.property) (cons_primes (proved52973.property) empty_primes))) (by decide +kernel))
    have h18 : Node 18718700360 112311912904 12 :=
      move 18718700359 112311912921 786183679685 0 17 h17 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311912921 786183679685 0 (by decide +kernel))
    have h19 : Node 18718700363 112311912895 12 :=
      move 18718700360 112311912904 786183679589 2 7 h18 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311912904 786183679589 2 (by decide +kernel))
    have h20 : Node 18718700378 112311912858 12 :=
      move 18718700363 112311912895 786183679553 14 23 h19 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311912895 786183679553 14 (by decide +kernel))
    have h21 : Node 18718700384 112311912846 12 :=
      move 18718700378 112311912858 786183679421 5 7 h20 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311912858 786183679421 5 (by decide +kernel))
    have h22 : Node 18718700386 112311912840 12 :=
      move 18718700384 112311912846 786183679385 1 5 h21 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311912846 786183679385 1 (by decide +kernel))
    have h23 : Node 18718873640 112311364024 12 :=
      move 18718700386 112311912840 786183679361 173253 375563 h22 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 112311912840 786183679361 173253 [2093347,375563] (by decide) (by decide +kernel)
          (cons_primes (proved2093347.property) (cons_primes (proved375563.property) empty_primes)) (by decide +kernel))
    have h24 : Node 18718873776 112311363608 12 :=
      move 18718873640 112311364024 786181425989 135 281 h23 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 112311364024 786181425989 135 [281,2797798669] (by decide) (by decide +kernel)
          (cons_primes (proved281.property) (cons_primes (proved2797798669.property) empty_primes)) (by decide +kernel))
    have h25 : Node 18718873778 112311363560 12 :=
      move 18718873776 112311363608 786181424309 1 47 h24 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311363608 786181424309 1 (by decide +kernel))
    have h26 : Node 18718873779 112311363531 12 :=
      move 18718873778 112311363560 786181424033 0 29 h25 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311363560 786181424033 0 (by decide +kernel))
    have h27 : Node 18718873781 112311363525 12 :=
      move 18718873779 112311363531 786181423865 1 5 h26 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311363531 786181423865 1 (by decide +kernel))
    have h28 : Node 18718873791 112311363505 12 :=
      move 18718873781 112311363525 786181423841 9 11 h27 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311363525 786181423841 9 (by decide +kernel))
    have h29 : Node 18718873795 112311363489 12 :=
      move 18718873791 112311363505 786181423781 3 13 h28 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311363505 786181423781 3 (by decide +kernel))
    have h30 : Node 18718873802 112311363472 12 :=
      move 18718873795 112311363489 786181423709 6 11 h29 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311363489 786181423709 6 (by decide +kernel))
    have h31 : Node 18718873811 112311363447 12 :=
      move 18718873802 112311363472 786181423649 8 17 h30 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 112311363472 786181423649 8 (by decide +kernel))
    have h32 : Node 18719095027 112310761351 12 :=
      move 18718873811 112311363447 786181423553 221215 380881 h31 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 112311363447 786181423553 221215 [380881,2064113] (by decide) (by decide +kernel)
          (cons_primes (proved380881.property) (cons_primes (proved2064113.property) empty_primes)) (by decide +kernel))
    exact finish 18719095027 112310761351 786179138273 h32 (by decide) (by decide) (proved786179138273.property)⟩

private def cycle14 : {z : ℕ // GoodZero z 14} :=
  ⟨917208994544, by
    have h0 : Node 131029856379 786179138273 13 := restart cycle13.property (by decide)
    have h1 : Node 131029856457 786179138087 13 :=
      move 131029856379 786179138273 5503253967917 77 109 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 786179138273 5503253967917 77 [109,709,71210957] (by decide) (by decide +kernel)
          (cons_primes (by decide +kernel) (cons_primes (proved709.property) (cons_primes (proved71210957.property) empty_primes))) (by decide +kernel))
    exact finish 131029856457 786179138087 5503253967269 h1 (by decide) (by decide) (proved5503253967269.property)⟩

private def cycle15 : {z : ℕ // GoodZero z 15} :=
  ⟨6420462485098, by
    have h0 : Node 917208994545 5503253967269 14 := restart cycle14.property (by decide)
    have h1 : Node 917208994555 5503253967237 14 :=
      move 917208994545 5503253967269 38522777770889 9 23 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 5503253967269 38522777770889 9 (by decide +kernel))
    have h2 : Node 917208994559 5503253967217 14 :=
      move 917208994555 5503253967237 38522777770757 3 17 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 5503253967237 38522777770757 3 (by decide +kernel))
    have h3 : Node 917208994561 5503253967067 14 :=
      move 917208994559 5503253967217 38522777770661 1 149 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 5503253967217 38522777770661 1 (by decide +kernel))
    have h4 : Node 917208994572 5503253967046 14 :=
      move 917208994561 5503253967067 38522777769773 10 11 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 5503253967067 38522777769773 10 (by decide +kernel))
    have h5 : Node 917209130654 5503253354486 14 :=
      move 917208994572 5503253967046 38522777769713 136081 476479 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 5503253967046 38522777769713 136081 [476479,80848847] (by decide) (by decide +kernel)
          (cons_primes (proved476479.property) (cons_primes (proved80848847.property) empty_primes)) (by decide +kernel))
    have h6 : Node 917209130656 5503253354480 14 :=
      move 917209130654 5503253354486 38522774910845 1 5 h5 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 5503253354486 38522774910845 1 (by decide +kernel))
    have h7 : Node 917209130658 5503253354450 14 :=
      move 917209130656 5503253354480 38522774910821 1 29 h6 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 5503253354480 38522774910821 1 (by decide +kernel))
    have h8 : Node 917209130664 5503253354434 14 :=
      move 917209130658 5503253354450 38522774910653 5 11 h7 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 5503253354450 38522774910653 5 (by decide +kernel))
    exact finish 917209130664 5503253354434 38522774910593 h8 (by decide) (by decide) (proved38522774910593.property)⟩

private def cycle16 : {z : ℕ // GoodZero z 16} :=
  ⟨44943234262674, by
    have h0 : Node 6420462485099 38522774910593 15 := restart cycle15.property (by decide)
    have h1 : Node 6420462485105 38522774910547 15 :=
      move 6420462485099 38522774910593 269659424374157 5 41 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 38522774910593 269659424374157 5 (by decide +kernel))
    have h2 : Node 6420462932283 38522771333043 15 :=
      move 6420462485105 38522774910547 269659424373917 447177 3130327 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 38522774910547 269659424373917 447177 [3130327,86144171] (by decide) (by decide +kernel)
          (cons_primes (proved3130327.property) (cons_primes (proved86144171.property) empty_primes)) (by decide +kernel))
    have h3 : Node 6420462932288 38522771333032 15 :=
      move 6420462932283 38522771333043 269659405591961 4 7 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 38522771333043 269659405591961 4 (by decide +kernel))
    have h4 : Node 6420462932291 38522771333025 15 :=
      move 6420462932288 38522771333032 269659405591925 2 5 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 38522771333032 269659405591925 2 (by decide +kernel))
    have h5 : Node 6420462932297 38522771333007 15 :=
      move 6420462932291 38522771333025 269659405591901 5 13 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 38522771333025 269659405591901 5 (by decide +kernel))
    have h6 : Node 6420462932303 38522771332991 15 :=
      move 6420462932297 38522771333007 269659405591829 5 11 h5 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 38522771333007 269659405591829 5 (by decide +kernel))
    have h7 : Node 6420462932341 38522771332853 15 :=
      move 6420462932303 38522771332991 269659405591769 37 101 h6 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 38522771332991 269659405591769 37 (by decide +kernel))
    have h8 : Node 6420462932347 38522771332837 15 :=
      move 6420462932341 38522771332853 269659405591169 5 11 h7 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 38522771332853 269659405591169 5 (by decide +kernel))
    have h9 : Node 6420462932371 38522771332783 15 :=
      move 6420462932347 38522771332837 269659405591109 23 31 h8 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 38522771332837 269659405591109 23 (by decide +kernel))
    have h10 : Node 6420462932383 38522771332755 15 :=
      move 6420462932371 38522771332783 269659405590929 11 17 h9 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 38522771332783 269659405590929 11 (by decide +kernel))
    have h11 : Node 6420462933401 38522771329451 15 :=
      move 6420462932383 38522771332755 269659405590833 1017 2287 h10 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 38522771332755 269659405590833 1017 [1471,2287,5431,14759] (by decide) (by decide +kernel)
          (cons_primes (proved1471.property) (cons_primes (proved2287.property) (cons_primes (proved5431.property) (cons_primes (proved14759.property) empty_primes)))) (by decide +kernel))
    have h12 : Node 6420462933567 38522771329113 15 :=
      move 6420462933401 38522771329451 269659405577117 165 173 h11 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 38522771329451 269659405577117 165 [173,1558724887729] (by decide) (by decide +kernel)
          (cons_primes (by decide +kernel) (cons_primes (proved1558724887729.property) empty_primes)) (by decide +kernel))
    have h13 : Node 6420462933569 38522771329105 15 :=
      move 6420462933567 38522771329113 269659405576085 1 7 h12 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 38522771329113 269659405576085 1 (by decide +kernel))
    exact finish 6420462933569 38522771329105 269659405576049 h13 (by decide) (by decide) (proved269659405576049.property)⟩

private def cycle17 : {z : ℕ // GoodZero z 17} :=
  ⟨314602636401812, by
    have h0 : Node 44943234262675 269659405576049 16 := restart cycle16.property (by decide)
    have h1 : Node 44943234263672 269659405573890 16 :=
      move 44943234262675 269659405576049 1887615839032349 996 1163 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 269659405576049 1887615839032349 996 [1163,1623057471223] (by decide) (by decide +kernel)
          (cons_primes (proved1163.property) (cons_primes (proved1623057471223.property) empty_primes)) (by decide +kernel))
    have h2 : Node 44943234263684 269659405573622 16 :=
      move 44943234263672 269659405573890 1887615839025377 11 257 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 269659405573890 1887615839025377 11 (by decide +kernel))
    have h3 : Node 44943235667751 269659400890573 16 :=
      move 44943234263684 269659405573622 1887615839023841 1404066 3278983 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 269659405573622 1887615839023841 1404066 [3278983,575671127] (by decide) (by decide +kernel)
          (cons_primes (proved3278983.property) (cons_primes (proved575671127.property) empty_primes)) (by decide +kernel))
    have h4 : Node 44943235667757 269659400890555 16 :=
      move 44943235667751 269659400890573 1887615819349949 5 13 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 269659400890573 1887615819349949 5 (by decide +kernel))
    have h5 : Node 44943235669201 269659400885495 16 :=
      move 44943235667757 269659400890555 1887615819349877 1443 3617 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 269659400890555 1887615819349877 1443 [3617,521873325781] (by decide) (by decide +kernel)
          (cons_primes (proved3617.property) (cons_primes (proved521873325781.property) empty_primes)) (by decide +kernel))
    have h6 : Node 44943235669211 269659400885457 16 :=
      move 44943235669201 269659400885495 1887615819328181 9 29 h5 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 269659400885495 1887615819328181 9 (by decide +kernel))
    have h7 : Node 44943235669500 269659400883158 16 :=
      move 44943235669211 269659400885457 1887615819328013 288 2011 h6 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 269659400885457 1887615819328013 288 [2011,531877,1764779] (by decide) (by decide +kernel)
          (cons_primes (proved2011.property) (cons_primes (proved531877.property) (cons_primes (proved1764779.property) empty_primes))) (by decide +kernel))
    have h8 : Node 44943235710437 269659400691431 16 :=
      move 44943235669500 269659400883158 1887615819315953 40936 150791 h7 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 269659400883158 1887615819315953 40936 [150791,12518093383] (by decide) (by decide +kernel)
          (cons_primes (proved150791.property) (cons_primes (proved12518093383.property) empty_primes)) (by decide +kernel))
    have h9 : Node 44943235710441 269659400691417 16 :=
      move 44943235710437 269659400691431 1887615818411213 3 11 h8 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 269659400691431 1887615818411213 3 (by decide +kernel))
    have h10 : Node 44943235710451 269659400691361 16 :=
      move 44943235710441 269659400691417 1887615818411153 9 47 h9 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 269659400691417 1887615818411153 9 (by decide +kernel))
    exact finish 44943235710451 269659400691361 1887615818410877 h10 (by decide) (by decide) (proved1887615818410877.property)⟩

private def cycle18 : {z : ℕ // GoodZero z 18} :=
  ⟨2202218443250648, by
    have h0 : Node 314602636401813 1887615818410877 17 := restart cycle17.property (by decide)
    have h1 : Node 314602636401816 1887615818410870 17 :=
      move 314602636401813 1887615818410877 13213310728876145 2 5 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615818410877 13213310728876145 2 (by decide +kernel))
    have h2 : Node 314602643201299 1887615802092107 17 :=
      move 314602636401816 1887615818410870 13213310728876121 6799482 9519281 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1887615818410870 13213310728876121 6799482 [9519281,1388057641] (by decide) (by decide +kernel)
          (cons_primes (proved9519281.property) (cons_primes (proved1388057641.property) empty_primes)) (by decide +kernel))
    have h3 : Node 314602643201310 1887615802092086 17 :=
      move 314602643201299 1887615802092107 13213310671760441 10 11 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615802092107 13213310671760441 10 (by decide +kernel))
    have h4 : Node 314602643201312 1887615802092072 17 :=
      move 314602643201310 1887615802092086 13213310671760381 1 13 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615802092086 13213310671760381 1 (by decide +kernel))
    have h5 : Node 314602643201321 1887615802092053 17 :=
      move 314602643201312 1887615802092072 13213310671760309 8 11 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615802092072 13213310671760309 8 (by decide +kernel))
    have h6 : Node 314602643201955 1887615802090669 17 :=
      move 314602643201321 1887615802092053 13213310671760249 633 751 h5 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1887615802092053 13213310671760249 633 [751,499607,35216257] (by decide) (by decide +kernel)
          (cons_primes (proved751.property) (cons_primes (proved499607.property) (cons_primes (proved35216257.property) empty_primes))) (by decide +kernel))
    have h7 : Node 314602643202225 1887615802089793 17 :=
      move 314602643201955 1887615802090669 13213310671755749 269 607 h6 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1887615802090669 13213310671755749 269 [607,203999,106707493] (by decide) (by decide +kernel)
          (cons_primes (proved607.property) (cons_primes (proved203999.property) (cons_primes (proved106707493.property) empty_primes))) (by decide +kernel))
    have h8 : Node 314602643202228 1887615802089772 17 :=
      move 314602643202225 1887615802089793 13213310671752113 2 19 h7 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615802089793 13213310671752113 2 (by decide +kernel))
    have h9 : Node 314602643202231 1887615802089765 17 :=
      move 314602643202228 1887615802089772 13213310671752005 2 5 h8 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615802089772 13213310671752005 2 (by decide +kernel))
    have h10 : Node 314602643202238 1887615802089752 17 :=
      move 314602643202231 1887615802089765 13213310671751981 6 7 h9 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615802089765 13213310671751981 6 (by decide +kernel))
    have h11 : Node 314602643202241 1887615802089745 17 :=
      move 314602643202238 1887615802089752 13213310671751945 2 5 h10 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615802089752 13213310671751945 2 (by decide +kernel))
    have h12 : Node 314602643202242 1887615802089698 17 :=
      move 314602643202241 1887615802089745 13213310671751921 0 47 h11 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615802089745 13213310671751921 0 (by decide +kernel))
    have h13 : Node 314602643202245 1887615802089689 17 :=
      move 314602643202242 1887615802089698 13213310671751645 2 7 h12 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615802089698 13213310671751645 2 (by decide +kernel))
    have h14 : Node 314602643203061 1887615802087921 17 :=
      move 314602643202245 1887615802089689 13213310671751609 815 953 h13 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1887615802089689 13213310671751609 815 [953,13864963978753] (by decide) (by decide +kernel)
          (cons_primes (proved953.property) (cons_primes (proved13864963978753.property) empty_primes)) (by decide +kernel))
    have h15 : Node 314602643203082 1887615802087864 17 :=
      move 314602643203061 1887615802087921 13213310671745897 20 37 h14 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615802087921 13213310671745897 20 (by decide +kernel))
    have h16 : Node 314602643203085 1887615802087855 17 :=
      move 314602643203082 1887615802087864 13213310671745681 2 7 h15 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615802087864 13213310671745681 2 (by decide +kernel))
    have h17 : Node 314602643203086 1887615802087850 17 :=
      move 314602643203085 1887615802087855 13213310671745645 0 5 h16 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615802087855 13213310671745645 0 (by decide +kernel))
    have h18 : Node 314602643203095 1887615802087825 17 :=
      move 314602643203086 1887615802087850 13213310671745621 8 17 h17 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615802087850 13213310671745621 8 (by decide +kernel))
    have h19 : Node 314602643203096 1887615802087800 17 :=
      move 314602643203095 1887615802087825 13213310671745525 0 25 h18 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615802087825 13213310671745525 0 (by decide +kernel))
    have h20 : Node 314602644950036 1887615798300880 17 :=
      move 314602643203096 1887615802087800 13213310671745381 1746939 2039981 h19 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1887615802087800 13213310671745381 1746939 [2039981,6477173401] (by decide) (by decide +kernel)
          (cons_primes (proved2039981.property) (cons_primes (proved6477173401.property) empty_primes)) (by decide +kernel))
    have h21 : Node 314602644950043 1887615798300851 17 :=
      move 314602644950036 1887615798300880 13213310659505501 6 23 h20 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615798300880 13213310659505501 6 (by decide +kernel))
    have h22 : Node 314602644950047 1887615798300841 17 :=
      move 314602644950043 1887615798300851 13213310659505369 3 7 h21 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615798300851 13213310659505369 3 (by decide +kernel))
    have h23 : Node 314602644950059 1887615798300817 17 :=
      move 314602644950047 1887615798300841 13213310659505333 11 13 h22 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615798300841 13213310659505333 11 (by decide +kernel))
    have h24 : Node 314602644950074 1887615798300766 17 :=
      move 314602644950059 1887615798300817 13213310659505261 14 37 h23 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615798300817 13213310659505261 14 (by decide +kernel))
    have h25 : Node 314602644950076 1887615798300760 17 :=
      move 314602644950074 1887615798300766 13213310659505045 1 5 h24 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615798300766 13213310659505045 1 (by decide +kernel))
    have h26 : Node 314602644950085 1887615798300739 17 :=
      move 314602644950076 1887615798300760 13213310659505021 8 13 h25 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615798300760 13213310659505021 8 (by decide +kernel))
    have h27 : Node 314602644950089 1887615798300575 17 :=
      move 314602644950085 1887615798300739 13213310659504949 3 161 h26 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615798300739 13213310659504949 3 (by decide +kernel))
    have h28 : Node 314602644950100 1887615798300548 17 :=
      move 314602644950089 1887615798300575 13213310659503989 10 17 h27 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1887615798300575 13213310659503989 10 (by decide +kernel))
    exact finish 314602644950100 1887615798300548 13213310659503893 h28 (by decide) (by decide) (proved13213310659503893.property)⟩

private def cycle19 : {z : ℕ // GoodZero z 19} :=
  ⟨15415529093601226, by
    have h0 : Node 2202218443250649 13213310659503893 18 := restart cycle18.property (by decide)
    have h1 : Node 2202218443250975 13213310659501287 18 :=
      move 2202218443250649 13213310659503893 92493174616527257 325 2281 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 13213310659503893 92493174616527257 325 [2281,108587,373427731] (by decide) (by decide +kernel)
          (cons_primes (proved2281.property) (cons_primes (proved108587.property) (cons_primes (proved373427731.property) empty_primes))) (by decide +kernel))
    have h2 : Node 2202218443252583 13213310659483863 18 :=
      move 2202218443250975 13213310659501287 92493174616513577 1607 15817 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 13213310659501287 92493174616513577 1607 [15817,5847706557281] (by decide) (by decide +kernel)
          (cons_primes (proved15817.property) (cons_primes (proved5847706557281.property) empty_primes)) (by decide +kernel))
    have h3 : Node 2202218443252585 13213310659483725 18 :=
      move 2202218443252583 13213310659483863 92493174616418681 1 137 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 13213310659483863 92493174616418681 1 (by decide +kernel))
    have h4 : Node 2202218443252586 13213310659483640 18 :=
      move 2202218443252585 13213310659483725 92493174616417865 0 85 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 13213310659483725 92493174616417865 0 (by decide +kernel))
    have h5 : Node 2202218443252816 13213310659482650 18 :=
      move 2202218443252586 13213310659483640 92493174616417361 229 761 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 13213310659483640 92493174616417361 229 [761,209569,579959929] (by decide) (by decide +kernel)
          (cons_primes (proved761.property) (cons_primes (proved209569.property) (cons_primes (proved579959929.property) empty_primes))) (by decide +kernel))
    have h6 : Node 2202218443252819 13213310659482637 18 :=
      move 2202218443252816 13213310659482650 92493174616412801 2 11 h5 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 13213310659482650 92493174616412801 2 (by decide +kernel))
    have h7 : Node 2202218443253010 13213310659482140 18 :=
      move 2202218443252819 13213310659482637 92493174616412741 190 307 h6 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 13213310659482637 92493174616412741 190 [307,27767,10850315089] (by decide) (by decide +kernel)
          (cons_primes (proved307.property) (cons_primes (proved27767.property) (cons_primes (proved10850315089.property) empty_primes))) (by decide +kernel))
    have h8 : Node 2202218443253011 13213310659482135 18 :=
      move 2202218443253010 13213310659482140 92493174616410905 0 5 h7 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 13213310659482140 92493174616410905 0 (by decide +kernel))
    have h9 : Node 2202218445857566 13213310647743674 18 :=
      move 2202218443253011 13213310659482135 92493174616410881 2604554 9133907 h8 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 13213310659482135 92493174616410881 2604554 [9133907,10126353883] (by decide) (by decide +kernel)
          (cons_primes (proved9133907.property) (cons_primes (proved10126353883.property) empty_primes)) (by decide +kernel))
    have h10 : Node 2202218445857571 13213310647743665 18 :=
      move 2202218445857566 13213310647743674 92493174561607445 4 5 h9 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 13213310647743674 92493174561607445 4 (by decide +kernel))
    have h11 : Node 2202218445857576 13213310647743654 18 :=
      move 2202218445857571 13213310647743665 92493174561607421 4 7 h10 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 13213310647743665 92493174561607421 4 (by decide +kernel))
    have h12 : Node 2202218445857581 13213310647743645 18 :=
      move 2202218445857576 13213310647743654 92493174561607385 4 5 h11 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 13213310647743654 92493174561607385 4 (by decide +kernel))
    exact finish 2202218445857581 13213310647743645 92493174561607361 h12 (by decide) (by decide) (proved92493174561607361.property)⟩

private def cycle20 : {z : ℕ // GoodZero z 20} :=
  ⟨107908703655208588, by
    have h0 : Node 15415529093601227 92493174561607361 19 := restart cycle19.property (by decide)
    exact finish 15415529093601227 92493174561607361 647452221931251533 h0 (by decide) (by decide) (proved647452221931251533.property)⟩

private def cycle21 : {z : ℕ // GoodZero z 21} :=
  ⟨755360925586458538, by
    have h0 : Node 107908703655208589 647452221931251533 20 := restart cycle20.property (by decide)
    have h1 : Node 107908703655208599 647452221931251501 20 :=
      move 107908703655208589 647452221931251533 4532165553518760737 9 23 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 647452221931251533 4532165553518760737 9 (by decide +kernel))
    have h2 : Node 107908703655208601 647452221931251495 20 :=
      move 107908703655208599 647452221931251501 4532165553518760605 1 5 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 647452221931251501 4532165553518760605 1 (by decide +kernel))
    have h3 : Node 107908703655208616 647452221931251374 20 :=
      move 107908703655208601 647452221931251495 4532165553518760581 14 107 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 647452221931251495 4532165553518760581 14 (by decide +kernel))
    have h4 : Node 107908703655208621 647452221931251365 20 :=
      move 107908703655208616 647452221931251374 4532165553518759945 4 5 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 647452221931251374 4532165553518759945 4 (by decide +kernel))
    have h5 : Node 107908703655209798 647452221931248756 20 :=
      move 107908703655208621 647452221931251365 4532165553518759921 1176 1433 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 647452221931251365 4532165553518759921 1176 [1433,21221,149036872997] (by decide) (by decide +kernel)
          (cons_primes (proved1433.property) (cons_primes (proved21221.property) (cons_primes (proved149036872997.property) empty_primes))) (by decide +kernel))
    have h6 : Node 107908703655209815 647452221931248723 20 :=
      move 107908703655209798 647452221931248756 4532165553518751329 16 17 h5 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 647452221931248756 4532165553518751329 16 (by decide +kernel))
    exact finish 107908703655209815 647452221931248723 4532165553518751233 h6 (by decide) (by decide) (proved4532165553518751233.property)⟩

private def cycle22 : {z : ℕ // GoodZero z 22} :=
  ⟨5287526479105209532, by
    have h0 : Node 755360925586458539 4532165553518751233 21 := restart cycle21.property (by decide)
    have h1 : Node 755360925586458545 4532165553518751187 21 :=
      move 755360925586458539 4532165553518751233 31725158874631258637 5 41 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 4532165553518751233 31725158874631258637 5 (by decide +kernel))
    have h2 : Node 755360925586458558 4532165553518751132 21 :=
      move 755360925586458545 4532165553518751187 31725158874631258397 12 43 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 4532165553518751187 31725158874631258397 12 (by decide +kernel))
    have h3 : Node 755360925586458560 4532165553518751112 21 :=
      move 755360925586458558 4532165553518751132 31725158874631258145 1 19 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 4532165553518751132 31725158874631258145 1 (by decide +kernel))
    have h4 : Node 755360925586458606 4532165553518750996 21 :=
      move 755360925586458560 4532165553518751112 31725158874631258037 45 71 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 4532165553518751112 31725158874631258037 45 (by decide +kernel))
    have h5 : Node 755360925586458610 4532165553518750956 21 :=
      move 755360925586458606 4532165553518750996 31725158874631257617 3 37 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 4532165553518750996 31725158874631257617 3 (by decide +kernel))
    have h6 : Node 755360925586458628 4532165553518750916 21 :=
      move 755360925586458610 4532165553518750956 31725158874631257401 17 23 h5 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 4532165553518750956 31725158874631257401 17 (by decide +kernel))
    have h7 : Node 755360925586458631 4532165553518750901 21 :=
      move 755360925586458628 4532165553518750916 31725158874631257269 2 13 h6 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 4532165553518750916 31725158874631257269 2 (by decide +kernel))
    exact finish 755360925586458631 4532165553518750901 31725158874631257197 h7 (by decide) (by decide) (proved31725158874631257197.property)⟩

private def cycle23 : {z : ℕ // GoodZero z 23} :=
  ⟨37012685353736433228, by
    have h0 : Node 5287526479105209533 31725158874631257197 22 := restart cycle22.property (by decide)
    have h1 : Node 5287526479105209536 31725158874631257190 22 :=
      move 5287526479105209533 31725158874631257197 222076112122418800385 2 5 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 31725158874631257197 222076112122418800385 2 (by decide +kernel))
    have h2 : Node 5287526479105214738 31725158874631245916 22 :=
      move 5287526479105209536 31725158874631257190 222076112122418800361 5201 6073 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 31725158874631257190 222076112122418800361 5201 [6073,36567777395425457] (by decide) (by decide +kernel)
          (cons_primes (proved6073.property) (cons_primes (proved36567777395425457.property) empty_primes)) (by decide +kernel))
    have h3 : Node 5287526479105214750 31725158874631245874 22 :=
      move 5287526479105214738 31725158874631245916 222076112122418763929 11 31 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 31725158874631245916 222076112122418763929 11 (by decide +kernel))
    have h4 : Node 5287526479105214866 31725158874631234900 22 :=
      move 5287526479105214750 31725158874631245874 222076112122418763749 115 10859 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 31725158874631245874 222076112122418763749 115 [10859,20450880571177711] (by decide) (by decide +kernel)
          (cons_primes (proved10859.property) (cons_primes (proved20450880571177711.property) empty_primes)) (by decide +kernel))
    have h5 : Node 5287526479105214878 31725158874631234870 22 :=
      move 5287526479105214866 31725158874631234900 222076112122418698601 11 19 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 31725158874631234900 222076112122418698601 11 (by decide +kernel))
    have h6 : Node 5287526479105214963 31725158874631234659 22 :=
      move 5287526479105214878 31725158874631234870 222076112122418698493 84 127 h5 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 31725158874631234870 222076112122418698493 84 [127,52224517,33482948327] (by decide) (by decide +kernel)
          (cons_primes (by decide +kernel) (cons_primes (proved52224517.property) (cons_primes (proved33482948327.property) empty_primes))) (by decide +kernel))
    have h7 : Node 5287526479105214973 31725158874631234639 22 :=
      move 5287526479105214963 31725158874631234659 222076112122418697737 9 11 h6 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 31725158874631234659 222076112122418697737 9 (by decide +kernel))
    have h8 : Node 5287526479105217917 31725158874631216535 22 :=
      move 5287526479105214973 31725158874631234639 222076112122418697677 2943 15161 h7 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 31725158874631234639 222076112122418697677 2943 [15161,14561,3091367,325411] (by decide) (by decide +kernel)
          (cons_primes (proved15161.property) (cons_primes (proved14561.property) (cons_primes (proved3091367.property) (cons_primes (proved325411.property) empty_primes)))) (by decide +kernel))
    have h9 : Node 5287526479105217918 31725158874631216516 22 :=
      move 5287526479105217917 31725158874631216535 222076112122418606717 0 19 h8 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 31725158874631216535 222076112122418606717 0 (by decide +kernel))
    have h10 : Node 5287526479105218302 31725158874631214932 22 :=
      move 5287526479105217918 31725158874631216516 222076112122418606609 383 1201 h9 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 31725158874631216516 222076112122418606609 383 [1201,214741,861080723549] (by decide) (by decide +kernel)
          (cons_primes (proved1201.property) (cons_primes (proved214741.property) (cons_primes (proved861080723549.property) empty_primes))) (by decide +kernel))
    have h11 : Node 5287526479105218305 31725158874631214923 22 :=
      move 5287526479105218302 31725158874631214932 222076112122418599409 2 7 h10 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 31725158874631214932 222076112122418599409 2 (by decide +kernel))
    exact finish 5287526479105218305 31725158874631214923 222076112122418599373 h11 (by decide) (by decide) (proved222076112122418599373.property)⟩

private def cycle24 : {z : ℕ // GoodZero z 24} :=
  ⟨259088797476152395296, by
    have h0 : Node 37012685353736433229 222076112122418599373 23 := restart cycle23.property (by decide)
    have h1 : Node 37012685353736612021 222076112122418003401 23 :=
      move 37012685353736433229 222076112122418599373 1554532784856930195617 178791 417181 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 222076112122418599373 1554532784856930195617 178791 [417181,3726278964902357] (by decide) (by decide +kernel)
          (cons_primes (proved417181.property) (cons_primes (proved3726278964902357.property) empty_primes)) (by decide +kernel))
    have h2 : Node 37012685353736612022 222076112122418003394 23 :=
      move 37012685353736612021 222076112122418003401 1554532784856927692537 0 7 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 222076112122418003401 1554532784856927692537 0 (by decide +kernel))
    have h3 : Node 37012685353736612038 222076112122418003342 23 :=
      move 37012685353736612022 222076112122418003394 1554532784856927692501 15 37 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 222076112122418003394 1554532784856927692501 15 (by decide +kernel))
    have h4 : Node 37012685353736612041 222076112122418003335 23 :=
      move 37012685353736612038 222076112122418003342 1554532784856927692285 2 5 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 222076112122418003342 1554532784856927692285 2 (by decide +kernel))
    have h5 : Node 37012685353737641090 222076112122414756224 23 :=
      move 37012685353736612041 222076112122418003335 1554532784856927692261 1029048 2218063 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 222076112122418003335 1554532784856927692261 1029048 [2218063,700851501899147] (by decide) (by decide +kernel)
          (cons_primes (proved2218063.property) (cons_primes (proved700851501899147.property) empty_primes)) (by decide +kernel))
    have h6 : Node 37012685353737641127 222076112122414756109 23 :=
      move 37012685353737641090 222076112122414756224 1554532784856914383889 36 79 h5 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 222076112122414756224 1554532784856914383889 36 (by decide +kernel))
    have h7 : Node 37012685353737641212 222076112122414755922 23 :=
      move 37012685353737641127 222076112122414756109 1554532784856914383421 84 103 h6 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 222076112122414756109 1554532784856914383421 84 [103,191,7746839,10200107843] (by decide) (by decide +kernel)
          (cons_primes (by decide +kernel) (cons_primes (by decide +kernel) (cons_primes (proved7746839.property) (cons_primes (proved10200107843.property) empty_primes)))) (by decide +kernel))
    have h8 : Node 37012685353737641294 222076112122414755702 23 :=
      move 37012685353737641212 222076112122414755922 1554532784856914382809 81 139 h7 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 222076112122414755922 1554532784856914382809 81 [139,541,571,1291,28043064431] (by decide) (by decide +kernel)
          (cons_primes (by decide +kernel) (cons_primes (proved541.property) (cons_primes (proved571.property) (cons_primes (proved1291.property) (cons_primes (proved28043064431.property) empty_primes))))) (by decide +kernel))
    have h9 : Node 37012685353737641295 222076112122414755569 23 :=
      move 37012685353737641294 222076112122414755702 1554532784856914381981 0 133 h8 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 222076112122414755702 1554532784856914381981 0 (by decide +kernel))
    have h10 : Node 37012685353737641297 222076112122414755557 23 :=
      move 37012685353737641295 222076112122414755569 1554532784856914381189 1 11 h9 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 222076112122414755569 1554532784856914381189 1 (by decide +kernel))
    have h11 : Node 37012685353737641299 222076112122414754997 23 :=
      move 37012685353737641297 222076112122414755557 1554532784856914381129 1 559 h10 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 222076112122414755557 1554532784856914381129 1 (by decide +kernel))
    have h12 : Node 37012685353737641302 222076112122414754988 23 :=
      move 37012685353737641299 222076112122414754997 1554532784856914377781 2 7 h11 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 222076112122414754997 1554532784856914377781 2 (by decide +kernel))
    have h13 : Node 37012685353737641306 222076112122414754980 23 :=
      move 37012685353737641302 222076112122414754988 1554532784856914377745 3 5 h12 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 222076112122414754988 1554532784856914377745 3 (by decide +kernel))
    have h14 : Node 37012685353737642071 222076112122414753225 23 :=
      move 37012685353737641306 222076112122414754980 1554532784856914377721 764 991 h13 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 222076112122414754980 1554532784856914377721 764 [991,1086103,1444292705777] (by decide) (by decide +kernel)
          (cons_primes (proved991.property) (cons_primes (proved1086103.property) (cons_primes (proved1444292705777.property) empty_primes))) (by decide +kernel))
    exact finish 37012685353737642071 222076112122414753225 1554532784856914371781 h14 (by decide) (by decide) (proved1554532784856914371781.property)⟩

private def cycle25 : {z : ℕ // GoodZero z 25} :=
  ⟨1813621582291038738814, by
    have h0 : Node 259088797476152395297 1554532784856914371781 24 := restart cycle24.property (by decide)
    have h1 : Node 259088797476152395375 1554532784856914371595 24 :=
      move 259088797476152395297 1554532784856914371781 10881729493998400602473 77 109 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784856914371781 10881729493998400602473 77 [109,971,11393,208139,43357141] (by decide) (by decide +kernel)
          (cons_primes (by decide +kernel) (cons_primes (proved971.property) (cons_primes (proved11393.property) (cons_primes (proved208139.property) (cons_primes (proved43357141.property) empty_primes))))) (by decide +kernel))
    have h2 : Node 259088797476152395376 1554532784856914371590 24 :=
      move 259088797476152395375 1554532784856914371595 10881729493998400601825 0 5 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856914371595 10881729493998400601825 0 (by decide +kernel))
    have h3 : Node 259088797476152395378 1554532784856914371476 24 :=
      move 259088797476152395376 1554532784856914371590 10881729493998400601801 1 113 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856914371590 10881729493998400601801 1 (by decide +kernel))
    have h4 : Node 259088797476152397930 1554532784856914365816 24 :=
      move 259088797476152395378 1554532784856914371476 10881729493998400601129 2551 3109 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784856914371476 10881729493998400601129 2551 [3109,3500073816017497781] (by decide) (by decide +kernel)
          (cons_primes (proved3109.property) (cons_primes (proved3500073816017497781.property) empty_primes)) (by decide +kernel))
    have h5 : Node 259088797476152423867 1554532784856914136559 24 :=
      move 259088797476152397930 1554532784856914365816 10881729493998400582481 25936 203321 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784856914365816 10881729493998400582481 25936 [203321,145531,367756345531] (by decide) (by decide +kernel)
          (cons_primes (proved203321.property) (cons_primes (proved145531.property) (cons_primes (proved367756345531.property) empty_primes))) (by decide +kernel))
    have h6 : Node 259088797476152425528 1554532784856914128748 24 :=
      move 259088797476152423867 1554532784856914136559 10881729493998399362561 1660 6151 h5 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784856914136559 10881729493998399362561 1660 [6151,1769099251178409911] (by decide) (by decide +kernel)
          (cons_primes (proved6151.property) (cons_primes (proved1769099251178409911.property) empty_primes)) (by decide +kernel))
    have h7 : Node 259088797476152425538 1554532784856914128716 24 :=
      move 259088797476152425528 1554532784856914128748 10881729493998399325661 9 23 h6 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856914128748 10881729493998399325661 9 (by decide +kernel))
    have h8 : Node 259088797476152425579 1554532784856914128633 24 :=
      move 259088797476152425538 1554532784856914128716 10881729493998399325529 40 43 h7 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856914128716 10881729493998399325529 40 (by decide +kernel))
    have h9 : Node 259088797476152425597 1554532784856914128575 24 :=
      move 259088797476152425579 1554532784856914128633 10881729493998399325277 17 41 h8 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856914128633 10881729493998399325277 17 (by decide +kernel))
    have h10 : Node 259088797476152425599 1554532784856914128567 24 :=
      move 259088797476152425597 1554532784856914128575 10881729493998399325037 1 7 h9 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856914128575 10881729493998399325037 1 (by decide +kernel))
    have h11 : Node 259088797476156044129 1554532784856905359091 24 :=
      move 259088797476152425599 1554532784856914128567 10881729493998399325001 3618529 5150947 h10 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784856914128567 10881729493998399325001 3618529 [5150947,2112568716781283] (by decide) (by decide +kernel)
          (cons_primes (proved5150947.property) (cons_primes (proved2112568716781283.property) empty_primes)) (by decide +kernel))
    have h12 : Node 259088797476156044131 1554532784856905359085 24 :=
      move 259088797476156044129 1554532784856905359091 10881729493998368419325 1 5 h11 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856905359091 10881729493998368419325 1 (by decide +kernel))
    have h13 : Node 259088797476156044140 1554532784856905359060 24 :=
      move 259088797476156044131 1554532784856905359085 10881729493998368419301 8 17 h12 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856905359085 10881729493998368419301 8 (by decide +kernel))
    have h14 : Node 259088797476156044141 1554532784856905359055 24 :=
      move 259088797476156044140 1554532784856905359060 10881729493998368419205 0 5 h13 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856905359060 10881729493998368419205 0 (by decide +kernel))
    have h15 : Node 259088797476156044151 1554532784856905359023 24 :=
      move 259088797476156044141 1554532784856905359055 10881729493998368419181 9 23 h14 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856905359055 10881729493998368419181 9 (by decide +kernel))
    have h16 : Node 259088797476156044161 1554532784856905358995 24 :=
      move 259088797476156044151 1554532784856905359023 10881729493998368419049 9 19 h15 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856905359023 10881729493998368419049 9 (by decide +kernel))
    have h17 : Node 259088797476156044168 1554532784856905358978 24 :=
      move 259088797476156044161 1554532784856905358995 10881729493998368418941 6 11 h16 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856905358995 10881729493998368418941 6 (by decide +kernel))
    have h18 : Node 259088797476156044174 1554532784856905358960 24 :=
      move 259088797476156044168 1554532784856905358978 10881729493998368418881 5 13 h17 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856905358978 10881729493998368418881 5 (by decide +kernel))
    have h19 : Node 259088797476156044179 1554532784856905358945 24 :=
      move 259088797476156044174 1554532784856905358960 10881729493998368418809 4 11 h18 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856905358960 10881729493998368418809 4 (by decide +kernel))
    have h20 : Node 259088797476156044186 1554532784856905358932 24 :=
      move 259088797476156044179 1554532784856905358945 10881729493998368418749 6 7 h19 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856905358945 10881729493998368418749 6 (by decide +kernel))
    have h21 : Node 259088797476156045518 1554532784856905352784 24 :=
      move 259088797476156044186 1554532784856905358932 10881729493998368418713 1331 4817 h20 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784856905358932 10881729493998368418713 1331 [4817,432073,5228343960193] (by decide) (by decide +kernel)
          (cons_primes (proved4817.property) (cons_primes (proved432073.property) (cons_primes (proved5228343960193.property) empty_primes))) (by decide +kernel))
    have h22 : Node 259088797476156271135 1554532784856904594387 24 :=
      move 259088797476156045518 1554532784856905352784 10881729493998368389817 225616 532781 h21 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784856905352784 10881729493998368389817 225616 [532781,20424394815127357] (by decide) (by decide +kernel)
          (cons_primes (proved532781.property) (cons_primes (proved20424394815127357.property) empty_primes)) (by decide +kernel))
    have h23 : Node 259088797476156271144 1554532784856904594348 24 :=
      move 259088797476156271135 1554532784856904594387 10881729493998365193137 8 31 h22 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856904594387 10881729493998365193137 8 (by decide +kernel))
    have h24 : Node 259088797476156271154 1554532784856904594326 24 :=
      move 259088797476156271144 1554532784856904594348 10881729493998365192957 9 13 h23 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856904594348 10881729493998365192957 9 (by decide +kernel))
    have h25 : Node 259088797476156271156 1554532784856904594320 24 :=
      move 259088797476156271154 1554532784856904594326 10881729493998365192885 1 5 h24 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856904594326 10881729493998365192885 1 (by decide +kernel))
    have h26 : Node 259088797476156271164 1554532784856904594302 24 :=
      move 259088797476156271156 1554532784856904594320 10881729493998365192861 7 11 h25 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856904594320 10881729493998365192861 7 (by decide +kernel))
    have h27 : Node 259088797476156271167 1554532784856904594287 24 :=
      move 259088797476156271164 1554532784856904594302 10881729493998365192801 2 13 h26 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856904594302 10881729493998365192801 2 (by decide +kernel))
    have h28 : Node 259088797476156271168 1554532784856904594280 24 :=
      move 259088797476156271167 1554532784856904594287 10881729493998365192729 0 7 h27 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856904594287 10881729493998365192729 0 (by decide +kernel))
    have h29 : Node 259088797476156271195 1554532784856904594061 24 :=
      move 259088797476156271168 1554532784856904594280 10881729493998365192693 26 193 h28 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856904594280 10881729493998365192693 26 (by decide +kernel))
    have h30 : Node 259088797476156271197 1554532784856904594049 24 :=
      move 259088797476156271195 1554532784856904594061 10881729493998365191541 1 11 h29 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856904594061 10881729493998365191541 1 (by decide +kernel))
    have h31 : Node 259088797476156271211 1554532784856904594017 24 :=
      move 259088797476156271197 1554532784856904594049 10881729493998365191481 13 19 h30 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784856904594049 10881729493998365191481 13 (by decide +kernel))
    have h32 : Node 259088797484707129062 1554532784833381476616 24 :=
      move 259088797476156271211 1554532784856904594017 10881729493998365191373 8550857850 14972259551 h31 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784856904594017 10881729493998365191373 8550857850 [14972259551,726792736723] (by decide) (by decide +kernel)
          (cons_primes (proved14972259551.property) (cons_primes (proved726792736723.property) empty_primes)) (by decide +kernel))
    have h33 : Node 259088797484707129081 1554532784833381476567 24 :=
      move 259088797484707129062 1554532784833381476616 10881729493908531634073 18 31 h32 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833381476616 10881729493908531634073 18 (by decide +kernel))
    have h34 : Node 259088797484707129085 1554532784833381476557 24 :=
      move 259088797484707129081 1554532784833381476567 10881729493908531633893 3 7 h33 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833381476567 10881729493908531633893 3 (by decide +kernel))
    have h35 : Node 259088797484707129091 1554532784833381476473 24 :=
      move 259088797484707129085 1554532784833381476557 10881729493908531633857 5 79 h34 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833381476557 10881729493908531633857 5 (by decide +kernel))
    have h36 : Node 259088797484707129092 1554532784833381476466 24 :=
      move 259088797484707129091 1554532784833381476473 10881729493908531633389 0 7 h35 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833381476473 10881729493908531633389 0 (by decide +kernel))
    have h37 : Node 259088797484707129095 1554532784833381476453 24 :=
      move 259088797484707129092 1554532784833381476466 10881729493908531633353 2 11 h36 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833381476466 10881729493908531633353 2 (by decide +kernel))
    have h38 : Node 259088797484707129106 1554532784833381476426 24 :=
      move 259088797484707129095 1554532784833381476453 10881729493908531633293 10 17 h37 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833381476453 10881729493908531633293 10 (by decide +kernel))
    have h39 : Node 259088797484707133075 1554532784833381465985 24 :=
      move 259088797484707129106 1554532784833381476426 10881729493908531633197 3968 6473 h38 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784833381476426 10881729493908531633197 3968 [6473,166613,10089820367153] (by decide) (by decide +kernel)
          (cons_primes (proved6473.property) (cons_primes (proved166613.property) (cons_primes (proved10089820367153.property) empty_primes))) (by decide +kernel))
    have h40 : Node 259088797484707133076 1554532784833381465980 24 :=
      move 259088797484707133075 1554532784833381465985 10881729493908531594365 0 5 h39 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833381465985 10881729493908531594365 0 (by decide +kernel))
    have h41 : Node 259088797484707133089 1554532784833381465949 24 :=
      move 259088797484707133076 1554532784833381465980 10881729493908531594341 12 19 h40 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833381465980 10881729493908531594341 12 (by decide +kernel))
    have h42 : Node 259088797484707320971 1554532784833380938541 24 :=
      move 259088797484707133089 1554532784833381465949 10881729493908531594233 187881 339527 h41 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784833381465949 10881729493908531594233 187881 [4323487799,339527,7412921] (by decide) (by decide +kernel)
          (cons_primes (proved4323487799.property) (cons_primes (proved339527.property) (cons_primes (proved7412921.property) empty_primes))) (by decide +kernel))
    have h43 : Node 259088797484707320976 1554532784833380938530 24 :=
      move 259088797484707320971 1554532784833380938541 10881729493908529557077 4 7 h42 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380938541 10881729493908529557077 4 (by decide +kernel))
    have h44 : Node 259088797484707320986 1554532784833380938508 24 :=
      move 259088797484707320976 1554532784833380938530 10881729493908529557041 9 13 h43 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380938530 10881729493908529557041 9 (by decide +kernel))
    have h45 : Node 259088797484707325510 1554532784833380901154 24 :=
      move 259088797484707320986 1554532784833380938508 10881729493908529556969 4523 32831 h44 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784833380938508 10881729493908529556969 4523 [32831,331446787911075799] (by decide) (by decide +kernel)
          (cons_primes (proved32831.property) (cons_primes (proved331446787911075799.property) empty_primes)) (by decide +kernel))
    have h46 : Node 259088797484707325519 1554532784833380901085 24 :=
      move 259088797484707325510 1554532784833380901154 10881729493908529359989 8 61 h45 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380901154 10881729493908529359989 8 (by decide +kernel))
    have h47 : Node 259088797484707325688 1554532784833380900408 24 :=
      move 259088797484707325519 1554532784833380901085 10881729493908529359629 168 509 h46 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784833380901085 10881729493908529359629 168 [271,509,36807479,2143259609] (by decide) (by decide +kernel)
          (cons_primes (proved271.property) (cons_primes (proved509.property) (cons_primes (proved36807479.property) (cons_primes (proved2143259609.property) empty_primes)))) (by decide +kernel))
    have h48 : Node 259088797484707325692 1554532784833380900392 24 :=
      move 259088797484707325688 1554532784833380900408 10881729493908529356581 3 13 h47 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380900408 10881729493908529356581 3 (by decide +kernel))
    have h49 : Node 259088797484707327495 1554532784833380895849 24 :=
      move 259088797484707325692 1554532784833380900392 10881729493908529356509 1802 2741 h48 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784833380900392 10881729493908529356509 1802 [2741,177953,22309178390633] (by decide) (by decide +kernel)
          (cons_primes (proved2741.property) (cons_primes (proved177953.property) (cons_primes (proved22309178390633.property) empty_primes))) (by decide +kernel))
    have h50 : Node 259088797484707327514 1554532784833380895794 24 :=
      move 259088797484707327495 1554532784833380895849 10881729493908529340069 18 37 h49 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380895849 10881729493908529340069 18 (by decide +kernel))
    have h51 : Node 259088797484707327521 1554532784833380895781 24 :=
      move 259088797484707327514 1554532784833380895794 10881729493908529339853 6 7 h50 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380895794 10881729493908529339853 6 (by decide +kernel))
    have h52 : Node 259088797484707328194 1554532784833380894418 24 :=
      move 259088797484707327521 1554532784833380895781 10881729493908529339817 672 691 h51 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784833380895781 10881729493908529339817 672 [691,15747799557031156787] (by decide) (by decide +kernel)
          (cons_primes (proved691.property) (cons_primes (proved15747799557031156787.property) empty_primes)) (by decide +kernel))
    have h53 : Node 259088797484707328201 1554532784833380894399 24 :=
      move 259088797484707328194 1554532784833380894418 10881729493908529335677 6 13 h52 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380894418 10881729493908529335677 6 (by decide +kernel))
    have h54 : Node 259088797484707328206 1554532784833380894390 24 :=
      move 259088797484707328201 1554532784833380894399 10881729493908529335605 4 5 h53 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380894399 10881729493908529335605 4 (by decide +kernel))
    have h55 : Node 259088797484707328301 1554532784833380894183 24 :=
      move 259088797484707328206 1554532784833380894390 10881729493908529335581 94 113 h54 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784833380894390 10881729493908529335581 94 [113,248111839,388125336883] (by decide) (by decide +kernel)
          (cons_primes (by decide +kernel) (cons_primes (proved248111839.property) (cons_primes (proved388125336883.property) empty_primes))) (by decide +kernel))
    have h56 : Node 259088797484707328444 1554532784833380893380 24 :=
      move 259088797484707328301 1554532784833380894183 10881729493908529334909 142 661 h55 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784833380894183 10881729493908529334909 142 [661,16462525709392631369] (by decide) (by decide +kernel)
          (cons_primes (proved661.property) (cons_primes (proved16462525709392631369.property) empty_primes)) (by decide +kernel))
    have h57 : Node 259088797484707328445 1554532784833380893373 24 :=
      move 259088797484707328444 1554532784833380893380 10881729493908529330949 0 7 h56 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380893380 10881729493908529330949 0 (by decide +kernel))
    have h58 : Node 259088797484707328461 1554532784833380893335 24 :=
      move 259088797484707328445 1554532784833380893373 10881729493908529330913 15 23 h57 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380893373 10881729493908529330913 15 (by decide +kernel))
    have h59 : Node 259088797484707328466 1554532784833380893324 24 :=
      move 259088797484707328461 1554532784833380893335 10881729493908529330781 4 7 h58 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380893335 10881729493908529330781 4 (by decide +kernel))
    have h60 : Node 259088797484707328470 1554532784833380893310 24 :=
      move 259088797484707328466 1554532784833380893324 10881729493908529330745 3 11 h59 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380893324 10881729493908529330745 3 (by decide +kernel))
    have h61 : Node 259088797484707328471 1554532784833380893305 24 :=
      move 259088797484707328470 1554532784833380893310 10881729493908529330685 0 5 h60 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380893310 10881729493908529330685 0 (by decide +kernel))
    have h62 : Node 259088797484707333924 1554532784833380877784 24 :=
      move 259088797484707328471 1554532784833380893305 10881729493908529330661 5452 10069 h61 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784833380893305 10881729493908529330661 5452 [10069,1080716008929241169] (by decide) (by decide +kernel)
          (cons_primes (proved10069.property) (cons_primes (proved1080716008929241169.property) empty_primes)) (by decide +kernel))
    have h63 : Node 259088797484707333938 1554532784833380877412 24 :=
      move 259088797484707333924 1554532784833380877784 10881729493908529270253 13 359 h62 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380877784 10881729493908529270253 13 (by decide +kernel))
    have h64 : Node 259088797484707333941 1554532784833380877405 24 :=
      move 259088797484707333938 1554532784833380877412 10881729493908529268105 2 5 h63 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380877412 10881729493908529268105 2 (by decide +kernel))
    have h65 : Node 259088797484707333973 1554532784833380877331 24 :=
      move 259088797484707333941 1554532784833380877405 10881729493908529268081 31 43 h64 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380877405 10881729493908529268081 31 (by decide +kernel))
    have h66 : Node 259088797484707333976 1554532784833380877310 24 :=
      move 259088797484707333973 1554532784833380877331 10881729493908529267829 2 19 h65 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380877331 10881729493908529267829 2 (by decide +kernel))
    have h67 : Node 259088797484707334148 1554532784833380876792 24 :=
      move 259088797484707333976 1554532784833380877310 10881729493908529267721 171 347 h66 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784833380877310 10881729493908529267721 171 [347,2273,13796502855737291] (by decide) (by decide +kernel)
          (cons_primes (proved347.property) (cons_primes (proved2273.property) (cons_primes (proved13796502855737291.property) empty_primes))) (by decide +kernel))
    have h68 : Node 259088797484707334151 1554532784833380876785 24 :=
      move 259088797484707334148 1554532784833380876792 10881729493908529265645 2 5 h67 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380876792 10881729493908529265645 2 (by decide +kernel))
    have h69 : Node 259088797484707334157 1554532784833380876677 24 :=
      move 259088797484707334151 1554532784833380876785 10881729493908529265621 5 103 h68 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380876785 10881729493908529265621 5 (by decide +kernel))
    have h70 : Node 259088797484707334164 1554532784833380876664 24 :=
      move 259088797484707334157 1554532784833380876677 10881729493908529265009 6 7 h69 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380876677 10881729493908529265009 6 (by decide +kernel))
    have h71 : Node 259088797484707334204 1554532784833380876468 24 :=
      move 259088797484707334164 1554532784833380876664 10881729493908529264973 39 157 h70 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380876664 10881729493908529264973 39 (by decide +kernel))
    have h72 : Node 259088797484707334211 1554532784833380876445 24 :=
      move 259088797484707334204 1554532784833380876468 10881729493908529264037 6 17 h71 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380876468 10881729493908529264037 6 (by decide +kernel))
    have h73 : Node 259088797484707334360 1554532784833380876028 24 :=
      move 259088797484707334211 1554532784833380876445 10881729493908529263941 148 269 h72 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784833380876445 10881729493908529263941 148 [269,5501,106349,69146561761] (by decide) (by decide +kernel)
          (cons_primes (proved269.property) (cons_primes (proved5501.property) (cons_primes (proved106349.property) (cons_primes (proved69146561761.property) empty_primes)))) (by decide +kernel))
    have h74 : Node 259088797484707336126 1554532784833380872200 24 :=
      move 259088797484707334360 1554532784833380876028 10881729493908529262333 1765 2063 h73 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784833380876028 10881729493908529262333 1765 [2063,121850149,43288509559] (by decide) (by decide +kernel)
          (cons_primes (proved2063.property) (cons_primes (proved121850149.property) (cons_primes (proved43288509559.property) empty_primes))) (by decide +kernel))
    have h75 : Node 259088797484707336132 1554532784833380872178 24 :=
      move 259088797484707336126 1554532784833380872200 10881729493908529249961 5 17 h74 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380872200 10881729493908529249961 5 (by decide +kernel))
    have h76 : Node 259088797484707336136 1554532784833380872170 24 :=
      move 259088797484707336132 1554532784833380872178 10881729493908529249865 3 5 h75 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380872178 10881729493908529249865 3 (by decide +kernel))
    have h77 : Node 259088797484707336139 1554532784833380872017 24 :=
      move 259088797484707336136 1554532784833380872170 10881729493908529249841 2 151 h76 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380872170 10881729493908529249841 2 (by decide +kernel))
    have h78 : Node 259088797484707336143 1554532784833380871991 24 :=
      move 259088797484707336139 1554532784833380872017 10881729493908529248941 3 23 h77 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380872017 10881729493908529248941 3 (by decide +kernel))
    have h79 : Node 259088797484707336161 1554532784833380871943 24 :=
      move 259088797484707336143 1554532784833380871991 10881729493908529248809 17 31 h78 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380871991 10881729493908529248809 17 (by decide +kernel))
    have h80 : Node 259088797484707336166 1554532784833380871932 24 :=
      move 259088797484707336161 1554532784833380871943 10881729493908529248629 4 7 h79 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380871943 10881729493908529248629 4 (by decide +kernel))
    have h81 : Node 259088797484707476509 1554532784833380584271 24 :=
      move 259088797484707336166 1554532784833380871932 10881729493908529248593 140342 147319 h80 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784833380871932 10881729493908529248593 140342 [147319,3758281,19653953087] (by decide) (by decide +kernel)
          (cons_primes (proved147319.property) (cons_primes (proved3758281.property) (cons_primes (proved19653953087.property) empty_primes))) (by decide +kernel))
    have h82 : Node 259088797484707476511 1554532784833380584265 24 :=
      move 259088797484707476509 1554532784833380584271 10881729493908528364685 1 5 h81 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380584271 10881729493908528364685 1 (by decide +kernel))
    have h83 : Node 259088797484707476547 1554532784833380583107 24 :=
      move 259088797484707476511 1554532784833380584265 10881729493908528364661 35 1123 h82 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380584265 10881729493908528364661 35 (by decide +kernel))
    have h84 : Node 259088797484707477278 1554532784833380581490 24 :=
      move 259088797484707476547 1554532784833380583107 10881729493908528357929 730 887 h83 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784833380583107 10881729493908528357929 730 [887,97649,125633802834383] (by decide) (by decide +kernel)
          (cons_primes (proved887.property) (cons_primes (proved97649.property) (cons_primes (proved125633802834383.property) empty_primes))) (by decide +kernel))
    have h85 : Node 259088797484707477290 1554532784833380581442 24 :=
      move 259088797484707477278 1554532784833380581490 10881729493908528352613 11 37 h84 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380581490 10881729493908528352613 11 (by decide +kernel))
    have h86 : Node 259088797484707494767 1554532784833380521563 24 :=
      move 259088797484707477290 1554532784833380581442 10881729493908528352397 17476 42403 h85 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784833380581442 10881729493908528352397 17476 [42403,256626406006851599] (by decide) (by decide +kernel)
          (cons_primes (proved42403.property) (cons_primes (proved256626406006851599.property) empty_primes)) (by decide +kernel))
    have h87 : Node 259088797484707494771 1554532784833380521555 24 :=
      move 259088797484707494767 1554532784833380521563 10881729493908528097985 3 5 h86 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380521563 10881729493908528097985 3 (by decide +kernel))
    have h88 : Node 259088797484707494773 1554532784833380521535 24 :=
      move 259088797484707494771 1554532784833380521555 10881729493908528097961 1 19 h87 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380521555 10881729493908528097961 1 (by decide +kernel))
    have h89 : Node 259088797484707494799 1554532784833380521239 24 :=
      move 259088797484707494773 1554532784833380521535 10881729493908528097853 25 271 h88 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380521535 10881729493908528097853 25 (by decide +kernel))
    have h90 : Node 259088797484707494800 1554532784833380521232 24 :=
      move 259088797484707494799 1554532784833380521239 10881729493908528096233 0 7 h89 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380521239 10881729493908528096233 0 (by decide +kernel))
    have h91 : Node 259088797484707494863 1554532784833380521057 24 :=
      move 259088797484707494800 1554532784833380521232 10881729493908528096197 62 113 h90 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380521232 10881729493908528096197 62 (by decide +kernel))
    have h92 : Node 259088797484707494866 1554532784833380521050 24 :=
      move 259088797484707494863 1554532784833380521057 10881729493908528095525 2 5 h91 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380521057 10881729493908528095525 2 (by decide +kernel))
    have h93 : Node 259088797484707495759 1554532784833380518615 24 :=
      move 259088797484707494866 1554532784833380521050 10881729493908528095501 892 1543 h92 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784833380521050 10881729493908528095501 892 [1543,7052319827549272907] (by decide) (by decide +kernel)
          (cons_primes (proved1543.property) (cons_primes (proved7052319827549272907.property) empty_primes)) (by decide +kernel))
    have h94 : Node 259088797484707495769 1554532784833380518595 24 :=
      move 259088797484707495759 1554532784833380518615 10881729493908528086249 9 11 h93 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380518615 10881729493908528086249 9 (by decide +kernel))
    have h95 : Node 259088797484707495772 1554532784833380518492 24 :=
      move 259088797484707495769 1554532784833380518595 10881729493908528086189 2 101 h94 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380518595 10881729493908528086189 2 (by decide +kernel))
    have h96 : Node 259088797484707495780 1554532784833380518474 24 :=
      move 259088797484707495772 1554532784833380518492 10881729493908528085589 7 11 h95 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380518492 10881729493908528085589 7 (by decide +kernel))
    have h97 : Node 259088797484707495796 1554532784833380518442 24 :=
      move 259088797484707495780 1554532784833380518474 10881729493908528085529 15 17 h96 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784833380518474 10881729493908528085529 15 (by decide +kernel))
    have h98 : Node 259088797496934441334 1554532784794411393722 24 :=
      move 259088797484707495796 1554532784833380518442 10881729493908528085433 12226945537 26742179183 h97 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784833380518442 10881729493908528085433 12226945537 [26742179183,406912593751] (by decide) (by decide +kernel)
          (cons_primes (proved26742179183.property) (cons_primes (proved406912593751.property) empty_primes)) (by decide +kernel))
    have h99 : Node 259088797496934441350 1554532784794411393666 24 :=
      move 259088797496934441334 1554532784794411393722 10881729493748075010341 15 41 h98 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784794411393722 10881729493748075010341 15 (by decide +kernel))
    have h100 : Node 259088797496934446090 1554532784794411326628 24 :=
      move 259088797496934441350 1554532784794411393666 10881729493748075010101 4739 62299 h99 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784794411393666 10881729493748075010101 4739 [62299,174669408718407599] (by decide) (by decide +kernel)
          (cons_primes (proved62299.property) (cons_primes (proved174669408718407599.property) empty_primes)) (by decide +kernel))
    have h101 : Node 259088797496934844806 1554532784794410508752 24 :=
      move 259088797496934446090 1554532784794411326628 10881729493748074636313 398715 419161 h100 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784794411326628 10881729493748074636313 398715 [419161,25960739414564033] (by decide) (by decide +kernel)
          (cons_primes (proved419161.property) (cons_primes (proved25960739414564033.property) empty_primes)) (by decide +kernel))
    have h102 : Node 259088797496934844821 1554532784794410508721 24 :=
      move 259088797496934844806 1554532784794410508752 10881729493748072121353 14 17 h101 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784794410508752 10881729493748072121353 14 (by decide +kernel))
    have h103 : Node 259088797496934844844 1554532784794410508586 24 :=
      move 259088797496934844821 1554532784794410508721 10881729493748072121257 22 113 h102 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784794410508721 10881729493748072121257 22 (by decide +kernel))
    have h104 : Node 259088797496934844846 1554532784794410508580 24 :=
      move 259088797496934844844 1554532784794410508586 10881729493748072120585 1 5 h103 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784794410508586 10881729493748072120585 1 (by decide +kernel))
    have h105 : Node 259088797496934844876 1554532784794410508490 24 :=
      move 259088797496934844846 1554532784794410508580 10881729493748072120561 29 61 h104 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784794410508580 10881729493748072120561 29 (by decide +kernel))
    have h106 : Node 259088797496934844887 1554532784794410508433 24 :=
      move 259088797496934844876 1554532784794410508490 10881729493748072120201 10 47 h105 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784794410508490 10881729493748072120201 10 (by decide +kernel))
    have h107 : Node 259088797496934844889 1554532784794410508415 24 :=
      move 259088797496934844887 1554532784794410508433 10881729493748072119925 1 17 h106 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784794410508433 10881729493748072119925 1 (by decide +kernel))
    have h108 : Node 259088797496934844937 1554532784794410508307 24 :=
      move 259088797496934844889 1554532784794410508415 10881729493748072119829 47 61 h107 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784794410508415 10881729493748072119829 47 (by decide +kernel))
    have h109 : Node 259088797496934845221 1554532784794410506843 24 :=
      move 259088797496934844937 1554532784794410508307 10881729493748072119469 283 1181 h108 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784794410508307 10881729493748072119469 283 [1181,9213996184376013649] (by decide) (by decide +kernel)
          (cons_primes (proved1181.property) (cons_primes (proved9213996184376013649.property) empty_primes)) (by decide +kernel))
    have h110 : Node 259088797496936636077 1554532784794406898775 24 :=
      move 259088797496934845221 1554532784794410506843 10881729493748072112389 1790855 1817213 h109 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784794410506843 10881729493748072112389 1790855 [1817213,5988142003027753] (by decide) (by decide +kernel)
          (cons_primes (proved1817213.property) (cons_primes (proved5988142003027753.property) empty_primes)) (by decide +kernel))
    have h111 : Node 259088797496936636200 1554532784794406898460 24 :=
      move 259088797496936636077 1554532784794406898775 10881729493748061209117 122 193 h110 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784794406898775 10881729493748061209117 122 [193,7897453,7139266052273] (by decide) (by decide +kernel)
          (cons_primes (by decide +kernel) (cons_primes (proved7897453.property) (cons_primes (proved7139266052273.property) empty_primes))) (by decide +kernel))
    have h112 : Node 259088797496936636201 1554532784794406898455 24 :=
      move 259088797496936636200 1554532784794406898460 10881729493748061207965 0 5 h111 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784794406898460 10881729493748061207965 0 (by decide +kernel))
    have h113 : Node 259088797496936636209 1554532784794406898437 24 :=
      move 259088797496936636201 1554532784794406898455 10881729493748061207941 7 11 h112 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784794406898455 10881729493748061207941 7 (by decide +kernel))
    have h114 : Node 259088797496936638207 1554532784794406894437 24 :=
      move 259088797496936636209 1554532784794406898437 10881729493748061207881 1997 2003 h113 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784794406898437 10881729493748061207881 1997 [2003,3041,1786489862993747] (by decide) (by decide +kernel)
          (cons_primes (proved2003.property) (cons_primes (proved3041.property) (cons_primes (proved1786489862993747.property) empty_primes))) (by decide +kernel))
    have h115 : Node 259088797497170671958 1554532784793868262024 24 :=
      move 259088797496936638207 1554532784794406894437 10881729493748061195869 234033750 304598663 h114 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784794406894437 10881729493748061195869 234033750 [304598663,35724810432763] (by decide) (by decide +kernel)
          (cons_primes (proved304598663.property) (cons_primes (proved35724810432763.property) empty_primes)) (by decide +kernel))
    have h116 : Node 259088797497170671964 1554532784793868262006 24 :=
      move 259088797497170671958 1554532784793868262024 10881729493746233603897 5 13 h115 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784793868262024 10881729493746233603897 5 (by decide +kernel))
    have h117 : Node 259088797497170671966 1554532784793868262000 24 :=
      move 259088797497170671964 1554532784793868262006 10881729493746233603825 1 5 h116 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784793868262006 10881729493746233603825 1 (by decide +kernel))
    have h118 : Node 259088797497170672088 1554532784793868261628 24 :=
      move 259088797497170671966 1554532784793868262000 10881729493746233603801 121 251 h117 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784793868262000 10881729493746233603801 121 [251,2903,16410767,910014451] (by decide) (by decide +kernel)
          (cons_primes (proved251.property) (cons_primes (proved2903.property) (cons_primes (proved16410767.property) (cons_primes (proved910014451.property) empty_primes)))) (by decide +kernel))
    have h119 : Node 259088797497170698170 1554532784793868194316 24 :=
      move 259088797497170672088 1554532784793868261628 10881729493746233602301 26081 41231 h118 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784793868261628 10881729493746233602301 26081 [3442759,41231,76659756469] (by decide) (by decide +kernel)
          (cons_primes (proved3442759.property) (cons_primes (proved41231.property) (cons_primes (proved76659756469.property) empty_primes))) (by decide +kernel))
    have h120 : Node 259088797497170698172 1554532784793868194302 24 :=
      move 259088797497170698170 1554532784793868194316 10881729493746233354921 1 13 h119 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784793868194316 10881729493746233354921 1 (by decide +kernel))
    have h121 : Node 259088797497170742414 1554532784793868003224 24 :=
      move 259088797497170698172 1554532784793868194302 10881729493746233354849 44241 146837 h120 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784793868194302 10881729493746233354849 44241 [146837,74107544377413277] (by decide) (by decide +kernel)
          (cons_primes (proved146837.property) (cons_primes (proved74107544377413277.property) empty_primes)) (by decide +kernel))
    have h122 : Node 259088797497170742424 1554532784793868003202 24 :=
      move 259088797497170742414 1554532784793868003224 10881729493746232473833 9 13 h121 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784793868003224 10881729493746232473833 9 (by decide +kernel))
    have h123 : Node 259088797497170748059 1554532784793867991699 24 :=
      move 259088797497170742424 1554532784793868003202 10881729493746232473761 5634 5869 h122 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784793868003202 10881729493746232473761 5634 [5869,1854102827354955269] (by decide) (by decide +kernel)
          (cons_primes (proved5869.property) (cons_primes (proved1854102827354955269.property) empty_primes)) (by decide +kernel))
    have h124 : Node 259088797497170748075 1554532784793867991617 24 :=
      move 259088797497170748059 1554532784793867991699 10881729493746232438553 15 67 h123 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784793867991699 10881729493746232438553 15 (by decide +kernel))
    have h125 : Node 259088797497170748141 1554532784793867991301 24 :=
      move 259088797497170748075 1554532784793867991617 10881729493746232438157 65 251 h124 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784793867991617 10881729493746232438157 65 [251,983,97499,452345761171] (by decide) (by decide +kernel)
          (cons_primes (proved251.property) (cons_primes (proved983.property) (cons_primes (proved97499.property) (cons_primes (proved452345761171.property) empty_primes)))) (by decide +kernel))
    have h126 : Node 259088797497170748543 1554532784793867990401 24 :=
      move 259088797497170748141 1554532784793867991301 10881729493746232436657 401 499 h125 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 1554532784793867991301 10881729493746232436657 401 [499,6379,3418572367731617] (by decide) (by decide +kernel)
          (cons_primes (proved499.property) (cons_primes (proved6379.property) (cons_primes (proved3418572367731617.property) empty_primes))) (by decide +kernel))
    have h127 : Node 259088797497170748547 1554532784793867990391 24 :=
      move 259088797497170748543 1554532784793867990401 10881729493746232433669 3 7 h126 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784793867990401 10881729493746232433669 3 (by decide +kernel))
    have h128 : Node 259088797497170748556 1554532784793867990304 24 :=
      move 259088797497170748547 1554532784793867990391 10881729493746232433633 8 79 h127 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784793867990391 10881729493746232433633 8 (by decide +kernel))
    have h129 : Node 259088797497170748561 1554532784793867990265 24 :=
      move 259088797497170748556 1554532784793867990304 10881729493746232433165 4 35 h128 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784793867990304 10881729493746232433165 4 (by decide +kernel))
    have h130 : Node 259088797497170748573 1554532784793867990241 24 :=
      move 259088797497170748561 1554532784793867990265 10881729493746232432961 11 13 h129 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 1554532784793867990265 10881729493746232432961 11 (by decide +kernel))
    exact finish 259088797497170748573 1554532784793867990241 10881729493746232432889 h130 (by decide) (by decide) (proved10881729493746232432889.property)⟩

private def cycle26 : {z : ℕ // GoodZero z 26} :=
  ⟨12695351076037271170726, by
    have h0 : Node 1813621582291038738815 10881729493746232432889 25 := restart cycle25.property (by decide)
    have h1 : Node 1813621582291038738825 10881729493746232432857 25 :=
      move 1813621582291038738815 10881729493746232432889 76172106456223627030229 9 23 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 10881729493746232432889 76172106456223627030229 9 (by decide +kernel))
    have h2 : Node 1813621582291038738826 10881729493746232432850 25 :=
      move 1813621582291038738825 10881729493746232432857 76172106456223627030097 0 7 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 10881729493746232432857 76172106456223627030097 0 (by decide +kernel))
    have h3 : Node 1813621582291038738900 10881729493746232432466 25 :=
      move 1813621582291038738826 10881729493746232432850 76172106456223627030061 73 311 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 10881729493746232432850 76172106456223627030061 73 [311,521,3361,139871534965571] (by decide) (by decide +kernel)
          (cons_primes (proved311.property) (cons_primes (proved521.property) (cons_primes (proved3361.property) (cons_primes (proved139871534965571.property) empty_primes)))) (by decide +kernel))
    have h4 : Node 1813621582291038738902 10881729493746232432454 25 :=
      move 1813621582291038738900 10881729493746232432466 76172106456223627028201 1 11 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 10881729493746232432466 76172106456223627028201 1 (by decide +kernel))
    have h5 : Node 1813621582291038739126 10881729493746232431600 25 :=
      move 1813621582291038738902 10881729493746232432454 76172106456223627028141 223 631 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 10881729493746232432454 76172106456223627028141 223 [631,120716492006693545211] (by decide) (by decide +kernel)
          (cons_primes (proved631.property) (cons_primes (proved120716492006693545211.property) empty_primes)) (by decide +kernel))
    exact finish 1813621582291038739126 10881729493746232431600 76172106456223627024361 h5 (by decide) (by decide) (proved76172106456223627024361.property)⟩

private def cycle27 : {z : ℕ // GoodZero z 27} :=
  ⟨88867457532260897304226, by
    have h0 : Node 12695351076037271170727 76172106456223627024361 26 := restart cycle26.property (by decide)
    have h1 : Node 12695351076037271188872 76172106456223626985048 26 :=
      move 12695351076037271170727 76172106456223627024361 533204745193565389170533 18144 21169 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 76172106456223627024361 533204745193565389170533 18144 [21169,25187998733693863157] (by decide) (by decide +kernel)
          (cons_primes (proved21169.property) (cons_primes (proved25187998733693863157.property) empty_primes)) (by decide +kernel))
    have h2 : Node 12695351076037271188876 76172106456223626985040 26 :=
      move 12695351076037271188872 76172106456223626985048 533204745193565389043525 3 5 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 76172106456223626985048 533204745193565389043525 3 (by decide +kernel))
    have h3 : Node 12695351076037271906588 76172106456223625405296 26 :=
      move 12695351076037271188876 76172106456223626985040 533204745193565389043501 717711 862033 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 76172106456223626985040 533204745193565389043501 717711 [862033,242480921,2550894757] (by decide) (by decide +kernel)
          (cons_primes (proved862033.property) (cons_primes (proved242480921.property) (cons_primes (proved2550894757.property) empty_primes))) (by decide +kernel))
    have h4 : Node 12695351076037271906600 76172106456223625405272 26 :=
      move 12695351076037271906588 76172106456223625405296 533204745193565383871309 11 13 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 76172106456223625405296 533204745193565383871309 11 (by decide +kernel))
    have h5 : Node 12695351076037271906960 76172106456223625404530 26 :=
      move 12695351076037271906600 76172106456223625405272 533204745193565383871237 359 383 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 76172106456223625405272 533204745193565383871237 359 [383,1392179491367011446139] (by decide) (by decide +kernel)
          (cons_primes (proved383.property) (cons_primes (proved1392179491367011446139.property) empty_primes)) (by decide +kernel))
    have h6 : Node 12695351076037271906961 76172106456223625404525 26 :=
      move 12695351076037271906960 76172106456223625404530 533204745193565383868945 0 5 h5 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 76172106456223625404530 533204745193565383868945 0 (by decide +kernel))
    have h7 : Node 12695351076037271906967 76172106456223625404489 26 :=
      move 12695351076037271906961 76172106456223625404525 533204745193565383868921 5 31 h6 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 76172106456223625404525 533204745193565383868921 5 (by decide +kernel))
    have h8 : Node 12695351076037271906970 76172106456223625404480 26 :=
      move 12695351076037271906967 76172106456223625404489 533204745193565383868741 2 7 h7 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 76172106456223625404489 533204745193565383868741 2 (by decide +kernel))
    have h9 : Node 12695351076037271906971 76172106456223625404475 26 :=
      move 12695351076037271906970 76172106456223625404480 533204745193565383868705 0 5 h8 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 76172106456223625404480 533204745193565383868705 0 (by decide +kernel))
    have h10 : Node 12695351076037271908054 76172106456223625399336 26 :=
      move 12695351076037271906971 76172106456223625404475 533204745193565383868681 1082 4057 h9 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 76172106456223625404475 533204745193565383868681 1082 [4057,131428332559419616433] (by decide) (by decide +kernel)
          (cons_primes (proved4057.property) (cons_primes (proved131428332559419616433.property) empty_primes)) (by decide +kernel))
    have h11 : Node 12695351076037271908056 76172106456223625399330 26 :=
      move 12695351076037271908054 76172106456223625399336 533204745193565383844345 1 5 h10 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 76172106456223625399336 533204745193565383844345 1 (by decide +kernel))
    have h12 : Node 12695351076037271908069 76172106456223625399305 26 :=
      move 12695351076037271908056 76172106456223625399330 533204745193565383844321 12 13 h11 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 76172106456223625399330 533204745193565383844321 12 (by decide +kernel))
    have h13 : Node 12695351076037271908088 76172106456223625399244 26 :=
      move 12695351076037271908069 76172106456223625399305 533204745193565383844249 18 43 h12 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 76172106456223625399305 533204745193565383844249 18 (by decide +kernel))
    have h14 : Node 12695351076037271908114 76172106456223625399188 26 :=
      move 12695351076037271908088 76172106456223625399244 533204745193565383843997 25 31 h13 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 76172106456223625399244 533204745193565383843997 25 (by decide +kernel))
    have h15 : Node 12695351076037271908119 76172106456223625399161 26 :=
      move 12695351076037271908114 76172106456223625399188 533204745193565383843817 4 23 h14 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 76172106456223625399188 533204745193565383843817 4 (by decide +kernel))
    have h16 : Node 12695351076037271908121 76172106456223625399155 26 :=
      move 12695351076037271908119 76172106456223625399161 533204745193565383843685 1 5 h15 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 76172106456223625399161 533204745193565383843685 1 (by decide +kernel))
    have h17 : Node 12695351076037271908224 76172106456223625398740 26 :=
      move 12695351076037271908121 76172106456223625399155 533204745193565383843661 102 313 h16 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 76172106456223625399155 533204745193565383843661 102 [313,383,4447857799894605259] (by decide) (by decide +kernel)
          (cons_primes (proved313.property) (cons_primes (proved383.property) (cons_primes (proved4447857799894605259.property) empty_primes))) (by decide +kernel))
    have h18 : Node 12695351076037271908227 76172106456223625398721 26 :=
      move 12695351076037271908224 76172106456223625398740 533204745193565383841789 2 17 h17 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 76172106456223625398740 533204745193565383841789 2 (by decide +kernel))
    have h19 : Node 12695351076037271908230 76172106456223625398712 26 :=
      move 12695351076037271908227 76172106456223625398721 533204745193565383841693 2 7 h18 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 76172106456223625398721 533204745193565383841693 2 (by decide +kernel))
    have h20 : Node 12695351076037271908873 76172106456223625395479 26 :=
      move 12695351076037271908230 76172106456223625398712 533204745193565383841657 642 2591 h19 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 76172106456223625398712 533204745193565383841657 642 [2591,205791101965868538727] (by decide) (by decide +kernel)
          (cons_primes (proved2591.property) (cons_primes (proved205791101965868538727.property) empty_primes)) (by decide +kernel))
    have h21 : Node 12695351076037271908883 76172106456223625395451 26 :=
      move 12695351076037271908873 76172106456223625395479 533204745193565383826117 9 19 h20 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 76172106456223625395479 533204745193565383826117 9 (by decide +kernel))
    have h22 : Node 12695351076037271908912 76172106456223625395320 26 :=
      move 12695351076037271908883 76172106456223625395451 533204745193565383826009 28 103 h21 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 76172106456223625395451 533204745193565383826009 28 (by decide +kernel))
    have h23 : Node 12695351076037271908916 76172106456223625395310 26 :=
      move 12695351076037271908912 76172106456223625395320 533204745193565383825397 3 7 h22 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 76172106456223625395320 533204745193565383825397 3 (by decide +kernel))
    exact finish 12695351076037271908916 76172106456223625395310 533204745193565383825361 h23 (by decide) (by decide) (proved533204745193565383825361.property)⟩

private def cycle28 : {z : ℕ // GoodZero z 28} :=
  ⟨622072202725810591105606, by
    have h0 : Node 88867457532260897304227 533204745193565383825361 27 := restart cycle27.property (by decide)
    have h1 : Node 88867457532260897304451 533204745193565383823571 27 :=
      move 88867457532260897304227 533204745193565383825361 3732433216354957686777533 223 1567 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 533204745193565383825361 3732433216354957686777533 223 [919,1567,1571,1649800203478951] (by decide) (by decide +kernel)
          (cons_primes (proved919.property) (cons_primes (proved1567.property) (cons_primes (proved1571.property) (cons_primes (proved1649800203478951.property) empty_primes)))) (by decide +kernel))
    have h2 : Node 88867457532267620908929 533204745193542971807601 27 :=
      move 88867457532260897304451 533204745193565383823571 3732433216354957686768137 6723604477 15688411493 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 533204745193565383823571 3732433216354957686768137 6723604477 [15688411493,237910206397909] (by decide) (by decide +kernel)
          (cons_primes (proved15688411493.property) (cons_primes (proved237910206397909.property) empty_primes)) (by decide +kernel))
    have h3 : Node 88867457532267620908931 533204745193542971807595 27 :=
      move 88867457532267620908929 533204745193542971807601 3732433216354863556299185 1 5 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 533204745193542971807601 3732433216354863556299185 1 (by decide +kernel))
    have h4 : Node 88867457532267620908947 533204745193542971807561 27 :=
      move 88867457532267620908931 533204745193542971807595 3732433216354863556299161 15 19 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 533204745193542971807595 3732433216354863556299161 15 (by decide +kernel))
    have h5 : Node 88867457532267621790981 533204745193542969314691 27 :=
      move 88867457532267620908947 533204745193542971807561 3732433216354863556299053 882033 1610837 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 533204745193542971807561 3732433216354863556299053 882033 [1610837,22689409,102121518841] (by decide) (by decide +kernel)
          (cons_primes (proved1610837.property) (cons_primes (proved22689409.property) (cons_primes (proved102121518841.property) empty_primes))) (by decide +kernel))
    have h6 : Node 88867457532267621790991 533204745193542969314659 27 :=
      move 88867457532267621790981 533204745193542969314691 3732433216354863546634037 9 23 h5 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 533204745193542969314691 3732433216354863546634037 9 (by decide +kernel))
    have h7 : Node 88867457532267621790995 533204745193542969314649 27 :=
      move 88867457532267621790991 533204745193542969314659 3732433216354863546633905 3 7 h6 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 533204745193542969314659 3732433216354863546633905 3 (by decide +kernel))
    have h8 : Node 88867457532267621791008 533204745193542969314608 27 :=
      move 88867457532267621790995 533204745193542969314649 3732433216354863546633869 12 29 h7 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 533204745193542969314649 3732433216354863546633869 12 (by decide +kernel))
    have h9 : Node 88867457532267621791014 533204745193542969314592 27 :=
      move 88867457532267621791008 533204745193542969314608 3732433216354863546633701 5 11 h8 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 533204745193542969314608 3732433216354863546633701 5 (by decide +kernel))
    exact finish 88867457532267621791014 533204745193542969314592 3732433216354863546633641 h9 (by decide) (by decide) (proved3732433216354863546633641.property)⟩

private def cycle29 : {z : ℕ // GoodZero z 29} :=
  ⟨4354505419080674137737394, by
    have h0 : Node 622072202725810591105607 3732433216354863546633641 28 := restart cycle28.property (by decide)
    have h1 : Node 622072202725810591105609 3732433216354863546633627 28 :=
      move 622072202725810591105607 3732433216354863546633641 26127032514484044826435493 1 13 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 3732433216354863546633641 26127032514484044826435493 1 (by decide +kernel))
    have h2 : Node 622072202725810591105639 3732433216354863546633551 28 :=
      move 622072202725810591105609 3732433216354863546633627 26127032514484044826435421 29 47 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 3732433216354863546633627 26127032514484044826435421 29 (by decide +kernel))
    have h3 : Node 622072202725810591105641 3732433216354863546633545 28 :=
      move 622072202725810591105639 3732433216354863546633551 26127032514484044826435145 1 5 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 3732433216354863546633551 26127032514484044826435145 1 (by decide +kernel))
    have h4 : Node 622072202725810591105649 3732433216354863546633467 28 :=
      move 622072202725810591105641 3732433216354863546633545 26127032514484044826435121 7 71 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 3732433216354863546633545 26127032514484044826435121 7 (by decide +kernel))
    have h5 : Node 622072202725810591106819 3732433216354863546630575 28 :=
      move 622072202725810591105649 3732433216354863546633467 26127032514484044826434701 1169 1723 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 3732433216354863546633467 26127032514484044826434701 1169 [1723,1478231,10257995463326977] (by decide) (by decide +kernel)
          (cons_primes (proved1723.property) (cons_primes (proved1478231.property) (cons_primes (proved10257995463326977.property) empty_primes))) (by decide +kernel))
    exact finish 622072202725810591106819 3732433216354863546630575 26127032514484044826424369 h5 (by decide) (by decide) (proved26127032514484044826424369.property)⟩

private def cycle30 : {z : ℕ // GoodZero z 30} :=
  ⟨30481537933547265742098792, by
    have h0 : Node 4354505419080674137737395 26127032514484044826424369 29 := restart cycle29.property (by decide)
    have h1 : Node 4354505419080674140515020 26127032514484044813925058 29 :=
      move 4354505419080674137737395 26127032514484044826424369 182889227601388313784970589 2777624 9721687 h0 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 26127032514484044826424369 182889227601388313784970589 2777624 [9721687,18812499065377059947] (by decide) (by decide +kernel)
          (cons_primes (proved9721687.property) (cons_primes (proved18812499065377059947.property) empty_primes)) (by decide +kernel))
    have h2 : Node 4354505419080674140515046 26127032514484044813925004 29 :=
      move 4354505419080674140515020 26127032514484044813925058 182889227601388313726640473 25 29 h1 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514484044813925058 182889227601388313726640473 25 (by decide +kernel))
    have h3 : Node 4354505419080674140515051 26127032514484044813924995 29 :=
      move 4354505419080674140515046 26127032514484044813925004 182889227601388313726640305 4 5 h2 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514484044813925004 182889227601388313726640305 4 (by decide +kernel))
    have h4 : Node 4354505419080674140520855 26127032514484044813912869 29 :=
      move 4354505419080674140515051 26127032514484044813924995 182889227601388313726640281 5803 6323 h3 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 26127032514484044813924995 182889227601388313726640281 5803 [6323,19589981,1476491425339487] (by decide) (by decide +kernel)
          (cons_primes (proved6323.property) (cons_primes (proved19589981.property) (cons_primes (proved1476491425339487.property) empty_primes))) (by decide +kernel))
    have h5 : Node 4354505419080674140520859 26127032514484044813912853 29 :=
      move 4354505419080674140520855 26127032514484044813912869 182889227601388313726602349 3 13 h4 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514484044813912869 182889227601388313726602349 3 (by decide +kernel))
    have h6 : Node 4354505419080674140520866 26127032514484044813912836 29 :=
      move 4354505419080674140520859 26127032514484044813912853 182889227601388313726602277 6 11 h5 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514484044813912853 182889227601388313726602277 6 (by decide +kernel))
    have h7 : Node 4354505419080674140520873 26127032514484044813912823 29 :=
      move 4354505419080674140520866 26127032514484044813912836 182889227601388313726602217 6 7 h6 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514484044813912836 182889227601388313726602217 6 (by decide +kernel))
    have h8 : Node 4354505419080674140520893 26127032514484044813912781 29 :=
      move 4354505419080674140520873 26127032514484044813912823 182889227601388313726602181 19 23 h7 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514484044813912823 182889227601388313726602181 19 (by decide +kernel))
    have h9 : Node 4354505419080674140520894 26127032514484044813912774 29 :=
      move 4354505419080674140520893 26127032514484044813912781 182889227601388313726602049 0 7 h8 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514484044813912781 182889227601388313726602049 0 (by decide +kernel))
    have h10 : Node 4354505419080674140520899 26127032514484044813912759 29 :=
      move 4354505419080674140520894 26127032514484044813912774 182889227601388313726602013 4 11 h9 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514484044813912774 182889227601388313726602013 4 (by decide +kernel))
    have h11 : Node 4354505419080674146402137 26127032514484044784571089 29 :=
      move 4354505419080674140520899 26127032514484044813912759 182889227601388313726601953 5881237 23460433 h10 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 26127032514484044813912759 182889227601388313726601953 5881237 [23460433,7795645868999447441] (by decide) (by decide +kernel)
          (cons_primes (proved23460433.property) (cons_primes (proved7795645868999447441.property) empty_primes)) (by decide +kernel))
    have h12 : Node 4354505419080674146402193 26127032514484044784570897 29 :=
      move 4354505419080674146402137 26127032514484044784571089 182889227601388313585839361 55 137 h11 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514484044784571089 182889227601388313585839361 55 (by decide +kernel))
    have h13 : Node 4354505419080674146402196 26127032514484044784570860 29 :=
      move 4354505419080674146402193 26127032514484044784570897 182889227601388313585838545 2 35 h12 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514484044784570897 182889227601388313585838545 2 (by decide +kernel))
    have h14 : Node 4354505419080674146402242 26127032514484044784570684 29 :=
      move 4354505419080674146402196 26127032514484044784570860 182889227601388313585838341 45 131 h13 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514484044784570860 182889227601388313585838341 45 (by decide +kernel))
    have h15 : Node 4354505419080674146402245 26127032514484044784570573 29 :=
      move 4354505419080674146402242 26127032514484044784570684 182889227601388313585837561 2 109 h14 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514484044784570684 182889227601388313585837561 2 (by decide +kernel))
    have h16 : Node 4354505419080674146402620 26127032514484044784568310 29 :=
      move 4354505419080674146402245 26127032514484044784570573 182889227601388313585836913 374 1889 h15 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 26127032514484044784570573 182889227601388313585836913 374 [1699,1889,21214847,2686104379589] (by decide) (by decide +kernel)
          (cons_primes (proved1699.property) (cons_primes (proved1889.property) (cons_primes (proved21214847.property) (cons_primes (proved2686104379589.property) empty_primes)))) (by decide +kernel))
    have h17 : Node 4354505419080674146402621 26127032514484044784568305 29 :=
      move 4354505419080674146402620 26127032514484044784568310 182889227601388313585825585 0 5 h16 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514484044784568310 182889227601388313585825585 0 (by decide +kernel))
    have h18 : Node 4354505419088145678153451 26127032514459139647449733 29 :=
      move 4354505419080674146402621 26127032514484044784568305 182889227601388313585825561 7471531750829 17433605367743 h17 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 26127032514484044784568305 182889227601388313585825561 7471531750829 [10490614175527,17433605367743] (by decide) (by decide +kernel)
          (cons_primes (proved10490614175527.property) (cons_primes (proved17433605367743.property) empty_primes)) (by decide +kernel))
    have h19 : Node 4354505419088145678153457 26127032514459139647449715 29 :=
      move 4354505419088145678153451 26127032514459139647449733 182889227601283711953619109 5 13 h18 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514459139647449733 182889227601283711953619109 5 (by decide +kernel))
    have h20 : Node 4354505419088145678153537 26127032514459139647449499 29 :=
      move 4354505419088145678153457 26127032514459139647449715 182889227601283711953619037 79 137 h19 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 26127032514459139647449715 182889227601283711953619037 79 [137,24317,54898131582958457753] (by decide) (by decide +kernel)
          (cons_primes (by decide +kernel) (cons_primes (proved24317.property) (cons_primes (proved54898131582958457753.property) empty_primes))) (by decide +kernel))
    have h21 : Node 4354505419088145678153549 26127032514459139647449391 29 :=
      move 4354505419088145678153537 26127032514459139647449499 182889227601283711953618221 11 97 h20 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514459139647449499 182889227601283711953618221 11 (by decide +kernel))
    have h22 : Node 4354505419088145678153551 26127032514459139647449385 29 :=
      move 4354505419088145678153549 26127032514459139647449391 182889227601283711953617645 1 5 h21 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514459139647449391 182889227601283711953617645 1 (by decide +kernel))
    have h23 : Node 4354505419088145678153578 26127032514459139647449276 29 :=
      move 4354505419088145678153551 26127032514459139647449385 182889227601283711953617621 26 83 h22 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514459139647449385 182889227601283711953617621 26 (by decide +kernel))
    have h24 : Node 4354505419088145678153581 26127032514459139647449257 29 :=
      move 4354505419088145678153578 26127032514459139647449276 182889227601283711953617129 2 17 h23 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514459139647449276 182889227601283711953617129 2 (by decide +kernel))
    have h25 : Node 4354505419088145678219069 26127032514459139647309561 29 :=
      move 4354505419088145678153581 26127032514459139647449257 182889227601283711953617033 65487 74209 h24 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 26127032514459139647449257 182889227601283711953617033 65487 [74209,7614088907,323678313691] (by decide) (by decide +kernel)
          (cons_primes (proved74209.property) (cons_primes (proved7614088907.property) (cons_primes (proved323678313691.property) empty_primes))) (by decide +kernel))
    have h26 : Node 4354505419088145678219071 26127032514459139647309555 29 :=
      move 4354505419088145678219069 26127032514459139647309561 182889227601283711953171785 1 5 h25 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514459139647309561 182889227601283711953171785 1 (by decide +kernel))
    have h27 : Node 4354505419088157178809149 26127032514459108563289987 29 :=
      move 4354505419088145678219071 26127032514459139647309555 182889227601283711953171761 11500590077 19583429491 h26 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 26127032514459139647309555 182889227601283711953171761 11500590077 [19583429491,9338978532096971] (by decide) (by decide +kernel)
          (cons_primes (proved19583429491.property) (cons_primes (proved9338978532096971.property) empty_primes)) (by decide +kernel))
    have h28 : Node 4354505419088157178809179 26127032514459108563289911 29 :=
      move 4354505419088157178809149 26127032514459108563289987 182889227601283594452594821 29 47 h27 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514459108563289987 182889227601283594452594821 29 (by decide +kernel))
    have h29 : Node 4354505419088157178809181 26127032514459108563289905 29 :=
      move 4354505419088157178809179 26127032514459108563289911 182889227601283594452594545 1 5 h28 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514459108563289911 182889227601283594452594545 1 (by decide +kernel))
    have h30 : Node 4354505419088157178809290 26127032514459108563289540 29 :=
      move 4354505419088157178809181 26127032514459108563289905 182889227601283594452594521 108 257 h29 (by decide) (by decide) (by decide)
        (by decide +kernel) (factor_skip 26127032514459108563289905 182889227601283594452594521 108 [257,22259,31970494442816833667] (by decide) (by decide +kernel)
          (cons_primes (proved257.property) (cons_primes (proved22259.property) (cons_primes (proved31970494442816833667.property) empty_primes))) (by decide +kernel))
    have h31 : Node 4354505419088157178809291 26127032514459108563289535 29 :=
      move 4354505419088157178809290 26127032514459108563289540 182889227601283594452592985 0 5 h30 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514459108563289540 182889227601283594452592985 0 (by decide +kernel))
    have h32 : Node 4354505419088157178809300 26127032514459108563289508 29 :=
      move 4354505419088157178809291 26127032514459108563289535 182889227601283594452592961 8 19 h31 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514459108563289535 182889227601283594452592961 8 (by decide +kernel))
    have h33 : Node 4354505419088157178809305 26127032514459108563289497 29 :=
      move 4354505419088157178809300 26127032514459108563289508 182889227601283594452592853 4 7 h32 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514459108563289508 182889227601283594452592853 4 (by decide +kernel))
    have h34 : Node 4354505419088157178809306 26127032514459108563289486 29 :=
      move 4354505419088157178809305 26127032514459108563289497 182889227601283594452592817 0 11 h33 (by decide) (by decide) (by decide)
        (by decide +kernel) (small_skip 26127032514459108563289497 182889227601283594452592817 0 (by decide +kernel))
    exact finish 4354505419088157178809306 26127032514459108563289486 182889227601283594452592757 h34 (by decide) (by decide) (proved182889227601283594452592757.property)⟩

theorem twentieth : GoodZero 15415529093601226 19 := cycle19.property

theorem zeroIndex_thirty : zeroIndex 30 = 30481537933547265742098792 := cycle30.property.2.2

theorem corrected_upper_bound : growthLimit < (11591746775863:ℝ)/10000000000000 := by
  calc
    _ ≤ upper 30 := limit_le 30
    _ < _ := by rw [upper,output,zeroIndex_thirty];norm_num

theorem confirmed : GoodZero 30481537933547265742098792 30 := cycle30.property

end OMA.CloitreFinite

theorem OMA.solution : OMA.R_oeis_a261306_R2.H1 := ⟨OMA.CloitreFinite.twentieth.1, OMA.CloitreFinite.twentieth.2.1⟩

namespace OMA.CloitreGrowth
open OMA.S_oeis_a261306
open OMA.R_oeis_a261306_R2

/-- A maximal reset-to-zero interval traverses each positive countdown value. -/
theorem maximal_trace {n : ℕ} (hn : 0<n) (hz : a n=0)
    (maximal : nextZero n=n+1+(6*n+5)) :
    ∀ d≤6*n+5, a (n+1+d)=(6*n+5)-d := by
  intro d
  induction d with
  | zero => intro hd; simpa using step_zero hn hz
  | succ d ih =>
    intro hd
    have old := ih (by omega)
    have hpos : 0<(6*n+5)-d := by omega
    have e := step_positive (by omega) old hpos
    have gp := Nat.gcd_pos_of_pos_left (6*(n+1+d)+5) hpos
    obtain ⟨j,hj,hzero⟩ := reaches_zero ((n+1+d)+1) _ (by omega) e
    have best := next_le n (j:=((n+1+d)+1)+j) (by omega) hzero
    rw [maximal] at best
    rw [show n+1+(d+1)=(n+1+d)+1 by omega,e]
    omega

/-- A maximal transition occurs exactly when the initial budget 7q+6 is prime. -/
theorem maximal_iff_prime (n : ℕ) (hn : 0<n) (hz : a n=0) :
    nextZero n=n+1+(6*n+5) ↔ (7*(6*n+5)+6).Prime := by
  let q:=6*n+5
  let m:=7*q+6
  have hm : m=6*((n+1)+q)+5 := by dsimp [m,q];omega
  have e : a (n+1)=q := step_zero hn hz
  constructor
  · intro mx
    have h := maximal_trace hn hz mx
    by_contra hc
    have hs := terminal_composite_bound (x:=q) (m:=m) (by dsimp [m,q];omega) hc (by
      intro j hj
      have e₁ : a ((n+1)+j)=q-j := h j hj.le
      have e₂ : a ((n+1)+j+1)=q-(j+1) := by
        simpa only [Nat.add_assoc] using h (j+1) (by omega)
      have hp : 0<q-j := by omega
      have es := step_positive (by omega) e₁ hp
      have gp := Nat.gcd_pos_of_pos_left (6*((n+1)+j)+5) hp
      have gle := Nat.gcd_le_left (6*((n+1)+j)+5) hp
      have hM : m=(6*((n+1)+j)+5)+6*(q-j) := by omega
      rw [Nat.coprime_iff_gcd_eq_one,hM,Nat.gcd_add_mul_right_right]
      omega)
    dsimp [m,q] at hs
    nlinarith [Nat.zero_le (n*n)]
  · intro hp
    obtain ⟨h0,positive,_⟩ := terminal_prime (by omega) e hm hp
    apply next_eq _ _ (by omega) h0
    intro i hi hj
    have off : i=(n+1)+(i-(n+1)) := by omega
    rw [off]
    apply positive
    dsimp [q]
    omega

theorem maximal_output_prime {k : ℕ} (h : output (k+1)+1=7*(output k+1)) :
    (output (k+1)).Prime := by
  have e : nextZero (zeroIndex k)=zeroIndex k+1+(6*zeroIndex k+5) := by
    change 6*nextZero (zeroIndex k)+5+1=7*(6*zeroIndex k+5+1) at h
    omega
  have hp := (maximal_iff_prime _ (zeroIndex_pos k) (zeroIndex_zero k)).mp e
  have eq : output (k+1)=7*(6*zeroIndex k+5)+6 := by
    change 6*nextZero (zeroIndex k)+5=_
    omega
  exact eq ▸ hp

theorem output_strictMono : StrictMono output := by
  apply strictMono_nat_of_lt_succ
  intro k
  have := (next_spec (zeroIndex k)).1
  change 6*zeroIndex k+5 < 6*nextZero (zeroIndex k)+5
  omega

/-- After every index there is a strictly submaximal transition. -/
theorem infinitely_many_contractions (K : ℕ) :
    ∃ k≥K, output (k+1)+1<7*(output k+1) := by
  by_contra! h
  have maxstep : ∀ k≥K, output (k+1)+1=7*(output k+1) :=
    fun k hk => le_antisymm (output_growth k) (h k hk)
  let t:=K+1
  let p:=output t
  have pp : p.Prime := maximal_output_prime (maxstep K le_rfl)
  have pl : 7<p := by
    have hp := zeroIndex_pos t
    change 7<6*zeroIndex t+5
    omega
  have formula : ∀ j, output (t+j)+1=7^j*(p+1) := by
    intro j
    induction j with
    | zero => simp [p]
    | succ j ih =>
      rw [← Nat.add_assoc,maxstep (t+j) (by dsimp [t];omega),ih,pow_succ]
      ring
  have cop : Nat.Coprime 7 p := by
    apply Nat.Coprime.symm
    apply pp.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd (by decide : 0<7) hd
    omega
  have mod := Nat.ModEq.pow_card_sub_one_eq_one pp cop
  have mult := mod.mul (Nat.ModEq.refl (p+1))
  have fe := formula (p-1)
  rw [←fe,one_mul] at mult
  have rem : output (t+(p-1)) ≡ p [MOD p] := Nat.ModEq.add_right_cancel' 1 mult
  have divides : p ∣ output (t+(p-1)) := (rem.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have jzero : t+(p-1)=(t+(p-2))+1 := by omega
  have pp₂ : (output (t+(p-1))).Prime := by
    rw [jzero]
    apply maximal_output_prime
    apply maxstep
    dsimp [t]
    omega
  have eq := (Nat.prime_dvd_prime_iff_eq pp pp₂).mp divides
  have big : p<output (t+(p-1)) := output_strictMono (show t<t+(p-1) by omega)
  omega

/-- Every finite normalized upper estimate strictly exceeds the actual limit. -/
theorem limit_lt (K : ℕ) : growthLimit < upper K := by
  obtain ⟨k,hk,h⟩ := infinitely_many_contractions K
  have hr : (output (k+1) : ℝ)+1<7*((output k : ℝ)+1) := by exact_mod_cast h
  have lt : upper (k+1)<upper k := by
    unfold upper
    rw [pow_succ (7:ℝ) (k+1)]
    calc
      _ < (7*((output k : ℝ)+1))/(7^(k+1)*7) :=
        (div_lt_div_iff_of_pos_right (by positivity)).mpr hr
      _ = _ := by field_simp
  exact (limit_le (k+1)).trans_lt (lt.trans_le (upper_antitone hk))

end OMA.CloitreGrowth

