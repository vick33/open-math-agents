import Mathlib

/-! Uniform sparsity of exponents whose power of two lies close below a decimal palindrome. -/

namespace PalindromeWindows

def isPal (m : ℕ) := (Nat.digits 10 m).reverse = Nat.digits 10 m
def cut (k m : ℕ) := (Nat.digits 10 m).length - k
def top (k m : ℕ) := m / 10 ^ cut k m

/-- Palindromes with the same final k digits have the same initial k digits. -/
theorem equal_top {k x y : ℕ} (hx : isPal x) (hy : isPal y)
    (lx : k ≤ (Nat.digits 10 x).length) (ly : k ≤ (Nat.digits 10 y).length)
    (h : x ≡ y [MOD 10^k]) : top k x = top k y := by
  have ht : (Nat.digits 10 x).take k = (Nat.digits 10 y).take k := by
    apply Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10)
    · simp [lx,ly]
    · intro a ha; exact Nat.digits_lt_base (by decide) (List.mem_of_mem_take ha)
    · intro a ha; exact Nat.digits_lt_base (by decide) (List.mem_of_mem_take ha)
    · rw [←Nat.self_mod_pow_eq_ofDigits_take k x (by decide),
          ←Nat.self_mod_pow_eq_ofDigits_take k y (by decide)]
      exact h
  have ht' := congrArg List.reverse ht
  unfold isPal at hx hy
  simp only [List.reverse_take,hx,hy] at ht'
  unfold top cut
  rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide),
      Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide), ht']

theorem no_carry {b m d n : ℕ} (hn : n < b) (hm : b ∣ m) (hd : b ∣ d) :
    (m+n)/d = m/d := by
  obtain ⟨x,rfl⟩ := hm
  obtain ⟨y,rfl⟩ := hd
  rw [←Nat.div_div_eq_div_mul, ←Nat.div_div_eq_div_mul]
  simp [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hn,
        Nat.mul_div_cancel_left _ (by omega : 0 < b)]

def period (k : ℕ) := (5^k).totient

theorem terminal_period {e k : ℕ} (he : k ≤ e) (j : ℕ) :
    2 ^ (e + period k*j) ≡ 2^e [MOD 10^k] := by
  have cp : Nat.Coprime 2 5 := by decide
  have h5 := (Nat.ModEq.pow_totient (cp.pow_right k)).pow j
  have h5' : 2^(e+period k*j) ≡ 2^e [MOD 5^k] := by
    simpa [period,pow_add,pow_mul] using h5.mul_left (2^e)
  have h2 : 2^(e+period k*j) ≡ 2^e [MOD 2^k] :=
    (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 (by omega : k ≤ e+period k*j))).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 he)).symm
  have h := (Nat.modEq_and_modEq_iff_modEq_mul (cp.pow k k)).mp ⟨h2,h5'⟩
  simpa only [←mul_pow, Nat.reduceMul] using h

theorem palindrome_powers_same_top {k e n j : ℕ} (he : k ≤ e)
    (h₁ : isPal (2^e+n)) (h₂ : isPal (2^(e+period k*j)+n))
    (l₁ : k ≤ (Nat.digits 10 (2^e+n)).length)
    (l₂ : k ≤ (Nat.digits 10 (2^(e+period k*j)+n)).length) :
    top k (2^(e+period k*j)+n) = top k (2^e+n) :=
  equal_top h₂ h₁ l₂ l₁ ((terminal_period he j).add_right n)

/-- Pairwise disjoint translates bound the count in every interval. -/
theorem count_translates (A : Finset ℕ) (u N t s : ℕ)
    (inside : ∀ a ∈ A, u ≤ a ∧ a < u+N)
    (separate : ∀ a ∈ A, ∀ b ∈ A, ∀ i < t, ∀ j < t,
      a+i*s=b+j*s → a=b ∧ i=j) :
    A.card*t ≤ N+t*s := by
  have h := Finset.card_le_card_of_injOn (s:=A ×ˢ Finset.range t)
      (t:=Finset.Ico u (u+N+t*s)) (fun p : ℕ × ℕ => p.1+p.2*s)
      (by
        intro p hp
        obtain ⟨ha,hi⟩ := Finset.mem_product.mp hp
        have hI := inside _ ha
        have hi' : p.2 < t := Finset.mem_range.mp hi
        have hm : p.2*s ≤ t*s := Nat.mul_le_mul_right _ (by omega)
        apply Finset.mem_Ico.mpr
        change u ≤ p.1+p.2*s ∧ p.1+p.2*s < u+N+t*s
        constructor <;> omega)
      (by
        rintro ⟨a,i⟩ ha ⟨b,j⟩ hb h
        obtain ⟨aa,ii⟩ := Finset.mem_product.mp ha
        obtain ⟨bb,jj⟩ := Finset.mem_product.mp hb
        obtain ⟨rfl,rfl⟩ := separate a aa b bb i (Finset.mem_range.mp ii) j (Finset.mem_range.mp jj) h
        rfl)
  simpa [Nat.card_Ico, Nat.add_assoc] using h
end PalindromeWindows

namespace PalindromeWindows
open Real
private theorem natAbs_real (a : ℤ) : (a.natAbs : ℝ) = |(a:ℝ)| := by
  calc
    (a.natAbs : ℝ) = ((a.natAbs : ℤ) : ℝ) := by simp
    _ = _ := by rw [Int.natCast_natAbs,Int.cast_abs]

theorem log_ratio_irrational : Irrational (log 2 / log 10) := by
  rw [irrational_iff_ne_rational]
  intro a b hb h
  have l₂ : 0 < log 2 := log_pos (by norm_num)
  have l₁₀ : 0 < log 10 := log_pos (by norm_num)
  have bb : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have h' := (div_eq_div_iff l₁₀.ne' bb).mp h
  have aa : a ≠ 0 := by
    rintro rfl
    simp [l₂.ne',bb] at h'
  have hab := congrArg abs h'
  simp only [abs_mul,abs_of_pos l₂,abs_of_pos l₁₀,←natAbs_real] at hab
  have ex : log ((2:ℝ)^b.natAbs) = log ((10:ℝ)^a.natAbs) := by
    rw [log_pow,log_pow]; linarith
  have poweq := log_injOn_pos (by positivity : 0 < (2:ℝ)^b.natAbs)
    (by positivity : 0 < (10:ℝ)^a.natAbs) ex
  have pe : (2:ℕ)^b.natAbs=10^a.natAbs := by exact_mod_cast poweq
  have d : 5 ∣ (2:ℕ)^b.natAbs :=
    pe ▸ dvd_trans (by decide : 5 ∣ (10:ℕ)) (dvd_pow_self _ (by simpa using aa : a.natAbs ≠ 0))
  exact (by decide : ¬5 ∣ (2:ℕ)) ((by decide : Nat.Prime 5).dvd_of_dvd_pow d)

theorem rotation_step (T t : ℕ) (hT : 0<T) (ht : 0<t) :
    ∃ s : ℕ, ∃ z : ℤ, log 10 / (4*t) < |(s*T:ℕ)*log 2-z*log 10| ∧
                           |(s*T:ℕ)*log 2-z*log 10| < log 10 / (2*t) := by
  have irr : Irrational ((T*log 2)/log 10) := by
    rw [mul_div_assoc]; exact log_ratio_irrational.natCast_mul hT.ne'
  have dense := dense_addSubgroupClosure_pair_iff.mpr irr
  have l : 0 < log 10 := log_pos (by norm_num)
  have tpos : 0 < (t:ℝ) := by exact_mod_cast ht
  have ab : log 10 / (4*t) < log 10 / (2*t) := by
    exact div_lt_div_of_pos_left l (by positivity) (by linarith)
  obtain ⟨x,hx,hb⟩ := dense.exists_between ab
  obtain ⟨m,n,heq⟩ := AddSubgroup.mem_closure_pair.mp hx
  have hxpos : 0<x := lt_trans (by positivity) hb.1
  simp only [zsmul_eq_mul] at heq
  by_cases hm : 0 ≤ m
  · refine ⟨m.natAbs,-n,?_⟩
    have hrs : (m.natAbs:ℝ) = m := by rw [natAbs_real,abs_of_nonneg (by exact_mod_cast hm)]
    have eq : ((m.natAbs*T:ℕ):ℝ)*log 2 - ((-n:ℤ):ℝ)*log 10=x := by
      push_cast; rw [hrs]; nlinarith only [heq]
    rw [eq,abs_of_pos hxpos];exact hb
  · refine ⟨m.natAbs,n,?_⟩
    have hrs : (m.natAbs:ℝ) = -m := by rw [natAbs_real,abs_of_neg (by exact_mod_cast lt_of_not_ge hm)]
    have eq : ((m.natAbs*T:ℕ):ℝ)*log 2 - (n:ℝ)*log 10 = -x := by
      push_cast; rw [hrs]; nlinarith only [heq]
    rw [eq,abs_neg,abs_of_pos hxpos];exact hb
end PalindromeWindows

namespace PalindromeWindows
open Real

theorem digits_long {k u e n : ℕ} (he : 4*(k+u+1) ≤ e) :
    k+u < (Nat.digits 10 (2^e+n)).length := by
  apply (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr
  calc
    10^(k+u) ≤ (2^4)^(k+u) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(4*(k+u)) := (pow_mul _ _ _).symm
    _ ≤ 2^e := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by omega

theorem band {k u e n : ℕ} (hk : 0<k) (he : 4*(k+u+1) ≤ e) (hn : n<2^u) :
    let m:=2^e+n
    let b:=top k m
    let c:=cut k m
    10^(k-1) ≤ b ∧
    log b ≤ (e:ℝ)*log 2 - (c:ℝ)*log 10 ∧
    (e:ℝ)*log 2 - (c:ℝ)*log 10 < log ((b:ℝ)+1) := by
  let m:=2^e+n
  let c:=cut k m
  let b:=top k m
  change 10^(k-1) ≤ b ∧ log b ≤ _ ∧ _ < log ((b:ℝ)+1)
  have len : k+u < (Nat.digits 10 m).length := digits_long he
  have hc : u ≤ c := by dsimp [c,cut]; omega
  have d₂ : 2^u ∣ 10^c := dvd_trans (pow_dvd_pow_of_dvd (by decide : 2 ∣ (10:ℕ)) u) (Nat.pow_dvd_pow 10 hc)
  have eqb : b = 2^e/10^c := no_carry hn (Nat.pow_dvd_pow 2 (by omega)) d₂
  have hlen : 10^((Nat.digits 10 m).length-1) ≤ m :=
    (Nat.lt_digits_length_iff (by decide) m).mp (by omega)
  have cb : 10^(k-1) ≤ b := by
    change 10^(k-1) ≤ m/10^c
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [←pow_add]
    convert hlen using 1
    congr 1; dsimp [c,cut];omega
  have bpos : 0 < b := lt_of_lt_of_le (by positivity) cb
  have bp : 0 < (b:ℝ) := by exact_mod_cast bpos
  have low : b * 10^c ≤ 2^e := eqb ▸ Nat.div_mul_le_self _ _
  have high : 2^e < (b+1)*10^c := by
    rw [eqb,mul_comm]; exact Nat.lt_mul_div_succ _ (by positivity)
  have lo : log ((b:ℝ)*10^c) ≤ log ((2:ℝ)^e) :=
    log_le_log (by positivity) (by exact_mod_cast low)
  have hi : log ((2:ℝ)^e) < log (((b:ℝ)+1)*10^c) :=
    log_lt_log (by positivity) (by exact_mod_cast high)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at lo
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hi
  exact ⟨cb,by linarith,by linarith⟩

private theorem log_cell_width (b : ℕ) (hb : 0<b) :
    log ((b:ℝ)+1) - log b ≤ 1/(b:ℝ) := by
  have h : (0:ℝ)<b := by exact_mod_cast hb
  rw [←log_div (by positivity) (by positivity)]
  convert log_le_sub_one_of_pos (by positivity : 0 < ((b:ℝ)+1)/b) using 1
  field_simp
  ring

theorem pair_band {k u e n j : ℕ} (hk : 0<k) (he : 4*(k+u+1) ≤ e)
    (hn : n<2^u) (p₁ : isPal (2^e+n)) (p₂ : isPal (2^(e+period k*j)+n)) :
    ∃ z : ℤ, |((period k*j:ℕ):ℝ)*log 2 - z*log 10| ≤ 1/(10:ℝ)^(k-1) := by
  let f:=e+period k*j
  let x:=2^e+n
  let y:=2^f+n
  have hf : 4*(k+u+1) ≤ f := by dsimp [f];omega
  have bx := band hk he hn
  have by' := band hk hf hn
  have same := palindrome_powers_same_top (by omega : k ≤ e) p₁ p₂
    (by have := digits_long (n:=n) he; omega)
    (by have := digits_long (n:=n) hf; change k ≤ (Nat.digits 10 (2^f+n)).length; omega)
  change top k y = top k x at same
  obtain ⟨lb,lo,hi⟩ := bx
  obtain ⟨_,lo',hi'⟩ := by'
  change log (top k y) ≤ (f:ℝ)*log 2 - (cut k y:ℝ)*log 10 at lo'
  change (f:ℝ)*log 2 - (cut k y:ℝ)*log 10 < log ((top k y:ℝ)+1) at hi'
  rw [same] at lo' hi'
  change log (top k x) ≤ (e:ℝ)*log 2 - (cut k x:ℝ)*log 10 at lo
  change (e:ℝ)*log 2 - (cut k x:ℝ)*log 10 < log ((top k x:ℝ)+1) at hi
  change 10^(k-1) ≤ top k x at lb
  have bp := lt_of_lt_of_le (by positivity : 0<10^(k-1)) lb
  have width := log_cell_width _ bp
  have reciprocal : (1:ℝ)/(top k x) ≤ 1/(10:ℝ)^(k-1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast lb)
  refine ⟨(cut k y : ℤ) - (cut k x : ℤ), ?_⟩
  have ff : (f:ℝ)=(e:ℝ)+((period k*j:ℕ):ℝ) := by simp [f]
  rw [ff] at lo' hi'
  push_cast only [Int.cast_sub,Int.cast_natCast]
  apply abs_le.mpr
  constructor <;> nlinarith
end PalindromeWindows

namespace PalindromeWindows
open Real

private theorem grid_distance (L a : ℝ) (hL : 0<L) (t : ℕ) (ht : 0<t)
    (z : ℤ) (lo : L/(4*t) < |a-z*L|) (hi : |a-z*L| < L/(2*t))
    (j : ℕ) (hj : 0<j) (jt : j ≤ t) (w : ℤ) :
    L/(4*t) < |(j:ℝ)*a-w*L| := by
  let x:=a-(z:ℝ)*L
  let v : ℤ := w - j*z
  have tr : (0:ℝ)<t := by exact_mod_cast ht
  have jr : (1:ℝ)≤j := by exact_mod_cast hj
  have jtr : (j:ℝ)≤t := by exact_mod_cast jt
  have ht1 : (1:ℝ)≤t := by exact_mod_cast ht
  have ab : |(j:ℝ)*x|=(j:ℝ)*|x| := by rw [abs_mul,abs_of_nonneg (by positivity : 0≤(j:ℝ))]
  have ylo : L/(4*t) < |(j:ℝ)*x| := by
    rw [ab]; exact lt_of_lt_of_le lo (by nlinarith only [mul_nonneg (sub_nonneg.mpr jr) (abs_nonneg x)])
  have yhi : |(j:ℝ)*x|<L/2 := by
    rw [ab]
    calc
      (j:ℝ)*|x| ≤ (t:ℝ)*|x| := mul_le_mul_of_nonneg_right jtr (abs_nonneg x)
      _ < (t:ℝ)*(L/(2*t)) := mul_lt_mul_of_pos_left hi tr
      _ = L/2 := by field_simp
  have rewriteA : (j:ℝ)*a-w*L = (j:ℝ)*x-(v:ℝ)*L := by dsimp [v,x];push_cast;ring
  rw [rewriteA]
  by_cases hv : v=0
  · simpa [hv] using ylo
  · have av : (1:ℝ)≤|(v:ℝ)| := by
      rw [←Int.cast_abs];exact_mod_cast Int.one_le_abs hv
    have mag : L≤|(v:ℝ)*L| := by
      rw [abs_mul,abs_of_pos hL];nlinarith only [mul_nonneg (sub_nonneg.mpr av) hL.le]
    have triangle := abs_sub_abs_le_abs_sub ((v:ℝ)*L) ((j:ℝ)*x)
    rw [abs_sub_comm ((v:ℝ)*L)] at triangle
    have small : L/(4*t) ≤ L/2 := by
      apply div_le_div_of_nonneg_left hL.le (by norm_num)
      linarith
    linarith

theorem forbidden_step (H t : ℕ) (ht : 0<t) :
    ∃ D E : ℕ, ∀ n ≤ H, ∀ e ≥ E, ∀ j, 0<j → j≤t →
      isPal (2^e+n) → ¬isPal (2^(e+D*j)+n) := by
  have L : 0 < log 10 := log_pos (by norm_num)
  have tr : 0<(t:ℝ) := by exact_mod_cast ht
  obtain ⟨v,hv⟩ := exists_nat_gt (4*(t:ℝ)/log 10)
  let k:=v+1
  let u:=H+1
  have hk : 0<k := by simp [k]
  have Tpos : 0<period k := Nat.totient_pos.mpr (by positivity)
  have big : 4*(t:ℝ)/log 10 < (10:ℝ)^(k-1) := by
    rw [show k-1=v by simp [k]]
    exact lt_trans hv (by exact_mod_cast (Nat.lt_pow_self (n:=v) (by decide : 1<10)))
  have width : 1/(10:ℝ)^(k-1) < log 10/(4*t) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have b := (div_lt_iff₀ L).mp big
    linarith
  obtain ⟨s,z,lo,hi⟩ := rotation_step _ _ Tpos ht
  refine ⟨s*period k,4*(k+u+1),?_⟩
  intro n hn e he j hj jt h₁ h₂
  have small : n<2^u := lt_trans (by dsimp [u];omega : n<u) (Nat.lt_pow_self (by decide))
  have p₂ : isPal (2^(e+period k*(s*j))+n) := by
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h₂
  obtain ⟨w,dist⟩ := pair_band hk he small h₁ p₂
  have far := grid_distance _ _ L t ht z lo hi j hj jt w
  have eq : (j:ℝ)*(((s*period k:ℕ):ℝ)*log 2) = ((period k*(s*j):ℕ):ℝ)*log 2 := by push_cast;ring
  rw [eq] at far
  linarith
end PalindromeWindows

namespace PalindromeWindows
open Finset
noncomputable def hits (H U N : ℕ) : Finset ℕ := by
  classical
  exact (Ico U (U+N)).filter (fun e => ∃ n ≤ H, isPal (2^e+n))

theorem packing_bound (H t : ℕ) (ht : 0<t) :
    ∃ C : ℕ, ∀ U N, t*(hits H U N).card ≤ (H+1)*N+C := by
  classical
  obtain ⟨D,E,step⟩ := forbidden_step H t ht
  refine ⟨E*t+(H+1)*(t*D),?_⟩
  intro U N
  let A (n:ℕ) := (Ico U (U+N)).filter (fun e => E≤e ∧ isPal (2^e+n))
  have group (n : ℕ) (hn : n≤H) : (A n).card*t ≤ N+t*D := by
    apply count_translates _ U N t D
    · intro a ha; exact mem_Ico.mp (mem_filter.mp ha).1
    · intro a ha b hb i hi j hj eq
      have collide {a b i j : ℕ} (aA : a∈A n) (bA : b∈A n)
          (lt : i<j) (jt : j<t) (eq : a+i*D=b+j*D) : False := by
        have m : (j-i)*D+i*D=j*D := by rw [←Nat.add_mul, Nat.sub_add_cancel lt.le]
        have ab : a=b+D*(j-i) := by rw [Nat.mul_comm D];omega
        have bh := (mem_filter.mp bA).2
        have ah := (mem_filter.mp aA).2.2
        rw [ab] at ah
        exact step n hn b bh.1 (j-i) (by omega) (by omega) bh.2 ah
      rcases lt_trichotomy i j with ij|rfl|ji
      · exact False.elim (collide ha hb ij hj eq)
      · exact ⟨by omega,rfl⟩
      · exact False.elim (collide hb ha ji hi eq.symm)
  have incl : hits H U N ⊆ (range E) ∪ (range (H+1)).biUnion A := by
    intro e hh
    obtain ⟨hI,n,hn,p⟩ := mem_filter.mp hh
    by_cases small : e<E
    · exact mem_union_left _ (mem_range.mpr small)
    · apply mem_union_right
      exact mem_biUnion.mpr ⟨n, mem_range.mpr (by omega), mem_filter.mpr ⟨hI,by omega,p⟩⟩
  have count : (hits H U N).card ≤ E + ∑ n ∈ range (H+1), (A n).card := by
    calc
      _ ≤ _ := card_le_card incl
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := by simp only [card_range]; exact Nat.add_le_add_left card_biUnion_le _
  have sum : (∑ n ∈ range (H+1), (A n).card)*t ≤ (H+1)*(N+t*D) := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _n ∈ range (H+1), (N+t*D) := by
        apply Finset.sum_le_sum
        intro n hn
        exact group n (by have := mem_range.mp hn;omega)
      _ = _ := by simp
  have mt := Nat.mul_le_mul_right t count
  rw [Nat.add_mul] at mt
  nlinarith only [mt,sum]

/-- Every sufficiently long interval has at most one hit per r exponents,
    for every reciprocal density r and every finite offset budget H. -/
theorem upper_banach_density_zero (H r : ℕ) :
    ∃ N₀ : ℕ, ∀ U N, N₀≤N → r*(hits H U N).card ≤ N := by
  let t:=(H+2)*(r+1)
  have ht : 0<t := by dsimp [t];positivity
  obtain ⟨C,B⟩ := packing_bound H t ht
  refine ⟨C,?_⟩
  intro U N hN
  have bound := B U N
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < H+2)
  calc
    (H+2)*(r*(hits H U N).card) ≤ t*(hits H U N).card := by dsimp [t];nlinarith
    _ ≤ (H+1)*N+C := bound
    _ ≤ (H+2)*N := by nlinarith
end PalindromeWindows

#print axioms PalindromeWindows.upper_banach_density_zero

