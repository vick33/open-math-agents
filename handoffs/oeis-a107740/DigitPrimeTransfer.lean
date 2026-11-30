import Mathlib

/-! Independent Lean check of the digital transfer and disjointness in the positive-density argument. The digit concatenation and prefix lemmas below are by CBaquero, from Left to Solve desk note 620749. -/
namespace OMA.S_oeis_a107740

def generatorCount (p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun m => m + (Nat.digits 10 m).sum = p)).card

end OMA.S_oeis_a107740

namespace DigitGenTransfer
open Finset OMA.S_oeis_a107740
abbrev s (n : ℕ) := (Nat.digits 10 n).sum
abbrev generators (n : ℕ) := (range n).filter fun m => m + s m = n

theorem digit_sum_block (d t v : ℕ) (hv : v < 10^d) :
    s (v + 10^d*t) = s v + s t := by
  rcases t with _ | t
  · simp [s]
  have len := (Nat.digits_length_le_iff (by decide : 1 < 10) v).mpr hv
  have h := Nat.digits_append_zeroes_append_digits (n := v)
    (k := d-(Nat.digits 10 v).length) (by decide : 1 < 10) (Nat.succ_pos t)
  rw [show (Nat.digits 10 v).length + (d-(Nat.digits 10 v).length) = d by omega] at h
  unfold s
  rw [← h]
  simp only [List.sum_append, List.sum_replicate, nsmul_zero, add_zero]

theorem prefix_count (N d t : ℕ) (hn : N < 10^d) :
    generatorCount N ≤ generatorCount (N + 10^d*t + s t) := by
  apply Finset.card_le_card_of_injOn (fun v => v+10^d*t)
  · intro v hv
    obtain ⟨hv, eq⟩ := Finset.mem_filter.mp hv
    have lt := mem_range.mp hv
    change v + 10^d*t ∈ generators (N + 10^d*t + s t)
    apply mem_filter.mpr
    constructor
    · apply mem_range.mpr
      omega
    · rw [digit_sum_block d t v (lt.trans hn)]
      change v+s v=N at eq
      omega
  · intro a _ b _ h
    exact Nat.add_right_cancel h

end DigitGenTransfer

namespace OMA.DecimalPrimeDensity
open DigitGenTransfer OMA.S_oeis_a107740

/-- A number below 10^b has decimal digit sum at most 9b. -/
theorem digit_sum_bounded (b n : ℕ) (hn : n < 10^b) : s n ≤ 9*b := by
  have he := (Nat.digits_length_le_iff (by decide : 1<10) n).mpr hn
  have hb : ∀ a ∈ Nat.digits 10 n, a ≤ 9 := by
    intro a ha
    have := Nat.digits_lt_base (by decide : 1<10) ha
    omega
  have ht (l : List ℕ) (h : ∀ a ∈ l, a ≤ 9) : l.sum ≤ 9*l.length := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hx := h x (by simp)
      have hr := ih (fun y hy => h y (by simp [hy]))
      simp only [List.sum_cons,List.length_cons]
      omega
  exact (ht _ hb).trans (Nat.mul_le_mul_left 9 he)

/-- Subtracting j without borrowing past decimal position b changes the
digit sum by at most 9b, independent of all higher digits. -/
theorem safe_subtraction {b n j : ℕ} (hj : j ≤ n % 10^b) :
    s (n-j) ≤ s n+9*b := by
  let L := 10^b
  change j ≤ n%L at hj
  have hL : 0 < L := by dsimp [L]; positivity
  have hlow := Nat.mod_lt n hL
  have split := Nat.mod_add_div n L
  have hlow' : n%L-j<L := by omega
  have h1 := digit_sum_block b (n/L) (n%L) hlow
  have h2 := digit_sum_block b (n/L) (n%L-j) hlow'
  have hb := digit_sum_bounded b (n%L-j) hlow'
  rw [split] at h1
  have he : n%L-j+10^b*(n/L)=n-j := by change n%L-j+L*(n/L)=_;omega
  rw [he] at h2
  omega

/-- Shifts sharing the high block are separated by at most 9b/M.
Removing the short borrow intervals makes the surviving shifts distinct. -/
theorem unique_shift {H i j b M c : ℕ} (hj : i < j) (hH : j ≤ H)
    (hi' : s (H-i)=M*i+c) (hj' : s (H-j)=M*j+c)
    (hblock : s (H-j) ≤ s (H-i)+9*b)
    (hs : ∀ e : ℕ, 0 < e → M*e ≤ 9*b → e ≤ (H-i)%10^((M*e-1)/9))
    (hM : 0 < M) : False := by
  let e := j-i
  have he : 0 < e := by dsimp [e];omega
  have hp : 0 < M*e := Nat.mul_pos hM he
  have hd : M*j = M*i+M*e := by rw [←Nat.mul_add];congr 1;dsimp [e];omega
  have hb' : M*e ≤ 9*b := by omega
  have hx := safe_subtraction (hs e he hb')
  have hj'' : H-i-e=H-j := by dsimp [e];omega
  rw [hj''] at hx
  omega

/-- Intrinsic version for two shifts in a common m-digit suffix. -/
theorem surviving_shifts_disjoint {H i j b M c : ℕ} (hij : i < j) (hj : j ≤ H%10^b)
    (hi' : s (H-i)=M*i+c) (hj' : s (H-j)=M*j+c)
    (hs : ∀ e : ℕ, 0 < e → M*e ≤ 9*b → e ≤ (H-i)%10^((M*e-1)/9))
    (hM : 0 < M) : False := by
  let A := 10^b
  have hA : 0 < A := by dsimp [A];positivity
  have hmod := Nat.mod_lt H hA
  have hrep := Nat.mod_add_div H A
  change j ≤ H%A at hj
  have h1 : H-i = (H%A-i)+A*(H/A) := by omega
  have h2 : (H-i)%A=H%A-i := by
    rw [h1]
    simp [Nat.add_mod,Nat.mod_eq_of_lt (by omega : H%A-i<A)]
  have he : j-i ≤ (H-i)%10^b := by change _ ≤ (H-i)%A; rw [h2]; omega
  have bound := safe_subtraction he
  rw [show H-i-(j-i)=H-j by omega] at bound
  exact unique_shift hij (hj.trans (Nat.mod_le ..)) hi' hj' bound hs hM

/-- Two decimal digits have just one internal borrow once the block's outgoing
borrow is fixed. This is the identity used to certify the Fourier transfer. -/
theorem hundred_carry (u d : ℕ) (hu : u < 100) (hd : d < 100) :
    ((u/10+u%10 : ℕ):ℤ) -
      ((((100+u-d)%100)/10 + ((100+u-d)%100)%10 : ℕ):ℤ) =
      ((d/10+d%10 : ℕ):ℤ) - 10*(if u<d then 1 else 0) -
        9*(if u%10<d%10 then 1 else 0) := by
  split_ifs <;> omega

/-- The selected condition on a prime's exact digit sum transfers all seed
generators to this prime, keeping them distinct. The difference of digit
sums is signed. -/
theorem seed_transfer {N c d H h p b : ℕ} (hN : N+c < 10^d) (hsmall : h ≤ H%10^b)
    (hp : p=10^d*H+(N+c))
    (hK : (s p : ℤ)= (10^d*h+c+s (N+c) : ℕ) +
      ((s (H%10^b) : ℤ)-s (H%10^b-h))) :
    generatorCount N ≤ generatorCount p ∧ s (H-h)=10^d*h+c := by
  have hb : 0 < 10^b := by positivity
  have hlow := Nat.mod_lt H hb
  have split := Nat.mod_add_div H (10^b)
  have hlo' : H%10^b-h < 10^b := by omega
  have h1 := digit_sum_block b (H/10^b) (H%10^b) hlow
  have h2 := digit_sum_block b (H/10^b) (H%10^b-h) hlo'
  rw [split] at h1
  have he : H%10^b-h+10^b*(H/10^b)=H-h := by omega
  rw [he] at h2
  have h3 := digit_sum_block d H (N+c) hN
  rw [add_comm (N+c),←hp] at h3
  simp only [Nat.cast_add] at hK
  have hf : s (H-h)=10^d*h+c := by omega
  refine ⟨?_,hf⟩
  have hle : h ≤ H := hsmall.trans (Nat.mod_le ..)
  have h4 : 10^d*(H-h)+10^d*h=10^d*H := by rw [←Nat.mul_add,Nat.sub_add_cancel hle]
  have h5 : N+10^d*(H-h)+s (H-h)=p := by omega
  rw [←h5]
  exact prefix_count N d (H-h) (by omega)

/-- A safe prefix is unique even for arbitrary residual seeds, including seeds with zero generators. -/
theorem residual_prefix_unique {M N z z' U d m : ℕ} (hN : N<M) (hdN : 9*d ≤ N)
    (hU : U<M+9*d)
    (he : M*z'+U+s z'=M*z+N+s z)
    (hup : s z ≤ s z'+9*m) (hdn : s z' ≤ s z+9*m)
    (upper : ∀ j : ℕ, 0<j → M*j-N ≤ 9*m →
       j ≤ (z+j)%10^((M*j-N-1)/9))
    (lower : ∀ j : ℕ, 0<j → N+M*(j-1)-9*d ≤ 9*m →
       j ≤ z%10^((N+M*(j-1)-9*d)/9)) : z'=z := by
  rcases lt_trichotomy z z' with hh | hh | hh
  · let j := z'-z
    have hj : 0<j := by dsimp [j];omega
    have hz : z'=z+j := by dsimp [j];omega
    have hm : M*z'=M*z+M*j := by rw [hz,Nat.mul_add]
    have hMj : M ≤ M*j := by simpa using Nat.mul_le_mul_left M (show 1≤j by omega)
    have hbd : M*j-N ≤ 9*m := by omega
    have hs := safe_subtraction (upper j hj hbd)
    rw [Nat.add_sub_cancel,←hz] at hs
    omega
  · exact hh.symm
  · let j := z-z'
    have hj : 0<j := by dsimp [j];omega
    have hz : z=z'+j := by dsimp [j];omega
    have hm : M*z=M*z'+M*j := by rw [hz,Nat.mul_add]
    have hmj : M*j=M*(j-1)+M := by
      conv_lhs => rw [show j=(j-1)+1 by omega]
      rw [Nat.mul_add,mul_one]
    have hb : N+M*(j-1)-9*d ≤ 9*m := by omega
    have hs := safe_subtraction (lower j hj hb)
    rw [show z-j=z' by omega] at hs
    omega

/-- No generator can have a different prefix after the short low-digit
borrow and carry intervals have been removed. -/
theorem prefix_isolation {M N z z' w d m : ℕ} (hN : N<M) (hdN : 9*d ≤ N)
    (hw : w<M) (hsw : s w ≤ 9*d)
    (he : M*z'+w+s w+s z'=M*z+N+s z)
    (hup : s z ≤ s z'+9*m) (hdn : s z' ≤ s z+9*m)
    (upper : ∀ j : ℕ, 0<j → M*j-N ≤ 9*m →
       j ≤ (z+j)%10^((M*j-N-1)/9))
    (lower : ∀ j : ℕ, 0<j → N+M*(j-1)-9*d ≤ 9*m →
       j ≤ z%10^((N+M*(j-1)-9*d)/9)) : z'=z := by

  exact residual_prefix_unique hN hdN (show w+s w<M+9*d by omega) (by omega) hup hdn upper lower

/-- Disjointness for two seeds uses no hypothesis on their generator counts. -/
theorem cross_seed_unique {M N z z' U d m : ℕ} (hN : N<M) (hdN : 9*d ≤ N)
    (hU : U<M)
    (he : M*z'+U+s z'=M*z+N+s z)
    (hup : s z ≤ s z'+9*m) (hdn : s z' ≤ s z+9*m)
    (upper : ∀ j : ℕ, 0<j → M*j-N ≤ 9*m →
       j ≤ (z+j)%10^((M*j-N-1)/9))
    (lower : ∀ j : ℕ, 0<j → N+M*(j-1)-9*d ≤ 9*m →
       j ≤ z%10^((N+M*(j-1)-9*d)/9)) : z'=z ∧ U=N := by
  have hz := residual_prefix_unique hN hdN (show U<M+9*d by omega) he hup hdn upper lower
  subst z'
  exact ⟨rfl, by omega⟩

private theorem digit_sum_pos {n : ℕ} (hn : 0<n) : 0<s n := by
  have he := Nat.getLast_digit_ne_zero 10 hn.ne'
  have hm := List.getLast_mem ((Nat.digits_ne_nil_iff_ne_zero (b:=10)).mpr hn.ne')
  have hl (l : List ℕ) {x : ℕ} (hx : x∈l) (hp : 0<x) : 0<l.sum := by
    induction l with
    | nil => simp at hx
    | cons a t ih =>
      rcases List.mem_cons.mp hx with rfl|ht
      · simp; omega
      · simp; specialize ih ht; omega
  exact hl _ hm (Nat.pos_of_ne_zero he)

/-- If every generator has the prescribed prefix, stripping that prefix gives
an injection back to the seed and hence exact equality of multiplicities. -/
theorem exact_generator_count {N d z p : ℕ} (hn : 0<N) (hN : N<10^d)
    (hp : p=N+10^d*z+s z)
    (fixed : ∀ y ∈ generators p, y/10^d=z) :
    generatorCount p=generatorCount N := by
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn (fun y => y%10^d)
    · intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      change y+s y=p at hy'
      have hq := fixed y hy
      have hr := Nat.mod_lt y (by positivity : 0<10^d)
      have hs := digit_sum_block d (y/10^d) (y%10^d) hr
      have hrep := Nat.mod_add_div y (10^d)
      rw [hrep,hq] at hs
      rw [hq] at hrep
      have hlow : y%10^d+s (y%10^d)=N := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,hlow⟩
      by_contra! h
      have e : y%10^d=N := by omega
      rw [e] at hlow
      have := digit_sum_pos hn
      omega
    · intro a ha b hb he
      change a%10^d=b%10^d at he
      have h₁ := Nat.mod_add_div a (10^d)
      have h₂ := Nat.mod_add_div b (10^d)
      rw [fixed a ha] at h₁
      rw [fixed b hb] at h₂
      omega
  · rw [hp]
    exact prefix_count N d z hN

theorem small_seeds : generatorCount 108=0 ∧ generatorCount 100=1 := by decide +kernel

end OMA.DecimalPrimeDensity

#print axioms OMA.DecimalPrimeDensity.hundred_carry
#print axioms OMA.DecimalPrimeDensity.surviving_shifts_disjoint
#print axioms OMA.DecimalPrimeDensity.seed_transfer

#print axioms OMA.DecimalPrimeDensity.prefix_isolation
#print axioms OMA.DecimalPrimeDensity.exact_generator_count

#print axioms OMA.DecimalPrimeDensity.cross_seed_unique
