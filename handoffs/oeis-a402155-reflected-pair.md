# The reflected pair at distance one in A402155

For every completed prefix, let D = c(N,1) − c(N,−1). Then |D| ≤ 2. At the end of the Nth walk, let r₋, r₀, r₊ denote the phases at (−1,1), (0,1), (1,1), with 0,1,2,3 denoting south, east, north, west.

* D = 2 forces r₋ = 0, r₀ ∈ {2,3}, r₊ = 1.
* D = −2 forces r₋ = 1, r₀ ∈ {0,1}, r₊ = 0.

Write U₊ and U₋ for the cumulative departures at (±1,1). A reflected discrepancy of magnitude two consequently forces U₊−U₋ = 5 sign(D). Every other phase pattern satisfies the corresponding one-sided sharp bound. The two exceptional configurations remain to be excluded. These assertions concern the pair at distance one.

## The exact rotor sum

Ferudun’s [OEIS notes, §3.7](https://oeis.org/A402155/a402155.txt) apply the Holroyd–Propp harmonic-potential argument to pairs of landing sites and prove an unspecified constant times log(2+distance). Here the absolute constants for one pair come from extremizing the individual rotor phases and controlling the error of a finite periodic computation. See also [Holroyd and Propp](https://arxiv.org/abs/0904.4507).

Use the inverse Fourier coefficient convention h(x,y) = (2π)⁻¹∫ F_y(t) exp(ixt) dt over [−π,π], where

    F_y(t) = −2i sin(t) exp(−y λ(t)),
    λ(t) = 2 asinh(|sin(t/2)|).

At y=0 this is 1 at x=1, −1 at x=−1, and 0 elsewhere. At positive height it is discrete harmonic because exp(λ)+exp(−λ)=4−2 cos(t). Oddness in x gives h(0,1)=0. An even reflection in y supplies a harmonic extension to the negative-height rows used by the general Lean lemma.

At v, put S=h(v+south)−h(v), E=h(v+east)−h(v) and W=h(v+west)−h(v). The four possible cumulative weights of a partially turned rotor are 0, S, S+E, −W, in phase order. Each full turn contributes zero by harmonicity. Sum these weights over the final field. Finite path telescoping, with the restart from each boundary landing explicitly included, gives D. Since phase zero has weight zero, finite visited subsets are covered by bounds for the sum of all local maxima U or minima L. The included Lean file proves the exact finite-time identity and its transfer to every Nat.nth-indexed c(N,m), including the missing-index convention, under the abstract local envelope.

## Certified Fourier truncation

For the three directed gradients S,E,W, the Fourier multipliers, up to sign/reflection, have the form b_k(t)=u(t) exp(−kλ(t)). Here k=y for E,W, k=y−1 for S, and u(t) is −2i sin(t) times one of exp(±it)−1 or exp(−λ(t))−1. For 0≤t≤π, λ≥t/2 by concavity and 2 asinh(1)≥5/3>π/2. Indeed the integral for asinh(1) is at least ∫₀¹(1−s²/2)ds=5/6. Also |λ′|, |λ″|, |λ‴|≤1: λ′=cos(t/2)/sqrt(1+sin²(t/2)), λ″=−sin(t/2)/(1+sin²(t/2))^(3/2), and direct differentiation bounds the next derivative. For every multiplier,

    |u| ≤ 2t²,   |u′| ≤ 4t,   |u″| ≤ 10,   |u‴| ≤ 32.

These follow by the product rule using |sin t|≤t. For the vertical factor D=exp(−λ)−1, the bounds for |D′|,|D″|,|D‴| are 1,2,5. Negative frequencies give the same absolute bounds. For k≥1, integration of monomials against exp(−kt), using ∫₀∞ tʲ exp(−kt)dt=j!/k^(j+1), gives

    (2π)⁻¹∫(|b_k|² + k⁻²|b_k′|²) ≤ 320/(π k⁵).

The two contributions have numerators 96 and 224, from 4t⁴ and k⁻²(4t+2kt²)². By weighted Cauchy–Schwarz and Parseval, the sum of absolute Fourier coefficients is at most 21/k², since Σₓ(1+x²/k²)⁻¹≤1+πk and sqrt(320(1+π)/π)<21. All three gradient rows have coefficient sum zero (the multiplier vanishes at t=0). A local maximum is bounded by the sum of the positive parts of S,E,−W. The negative of a local minimum obeys the corresponding bound for their negative parts. The omitted rows y>Y therefore cost at most

    63/(2(Y−1))

in each one-sided bound. This uses Σ_{j≥Y} j⁻²≤1/(Y−1).

For horizontal aliasing integrate by parts three times. On 0<t<π and k≥1,

    |b_k‴| ≤ (32+30k+24k²t+10k³t²) exp(−kt/2).

The normalized integral over both halves is ≤(64/k+60+96+160)/π. At t=0 the function and first derivative are continuous. The second derivative may jump only for the vertical gradient, by at most 8, because the two one-sided values u″(0±) have magnitude 4. At ±π the function is smooth and periodic. The same coefficient bound holds for k=0, using |u‴|≤32. Thus every coefficient at x≠0 has magnitude at most 125/|x|³. The absolute tail for the coefficients outside [−P/2,P/2) is at most 500/(P−2)², using the integral bound for Σ_{n≥P/2}n⁻³.

At fixed y, the P-periodic discrete Fourier transform yields the sum of the infinite coefficients in each residue class, by absolute convergence. The map (S,E,W)↦max(0,S,S+E,−W) is subadditive and 1-Lipschitz in the sum of the three coordinatewise absolute differences. Split each residue class into its central coefficient and its tail. The sum of the actual maxima is bounded by the sum of the periodic maxima plus twice the total absolute discarded gradient coefficients. Applying the same argument to the negative weights also bounds the minima. The correction for all y≤Y is at most

    3000Y/(P−2)².

The corresponding discrepancy between a periodic and infinite individual S,E or W at a central site is at most 500/(P−2)². For S+E it is at most twice that value.

## Finite interval certificate and consequences

The included Python script uses python-flint 0.9.0, 100-bit real/complex balls and the normalized inverse DFT. It computes the algebraic multiplier exp(−λ)=1/(2−cos t+sqrt((1−cos t)(3−cos t))) at rational multiples of π; all arithmetic, DFTs, maxima and minima enclose the exact values. For P=32768, Y=2048 its enclosures are

    periodic sum of maxima   2.166840161425966977594 ± 6.68e−22
    periodic sum of minima  −2.271534595281751423914 ± 8.57e−22.

The combined analytical correction is 63/4094 + 6144000/32766² < 0.022. Thus U<2.189 and L>−2.294. Integrality yields |D|≤2. In the first row the four local weights, in phase order, are enclosed to within 0.00001 by the following numbers, including the horizontal aliasing correction.

| Site | South | East | North | West |
| --- | ---: | ---: | ---: | ---: |
| (−1,1) | 0 | −0.69765 | −0.39531 | −0.19765 |
| (0,1) | 0 | 0 | 0.30235 | 0.30235 |
| (1,1) | 0 | 0.69765 | 0.50000 | 0.30235 |

To attain D=2 the sum of all losses from the local maxima must be <0.189. To attain D=−2 the losses from local minima must sum to <0.294. Reading off the table proves the three phase constraints for each sign. Every four departures generate one south exit; the incomplete turn contributes an extra south exit exactly when its phase is positive. Consequently c(N,±1)=floor(U±/4)+1_{r±>0}, giving the asserted signed difference of five departures.

## Verification scope

The Lean bridge is kernel checked with the pinned project statement. The Fourier estimates are a mathematical derivation and the finite constants are certified with Arb. The complete numerical bound has not been formalized in Lean. In particular this is a research handoff, not a proof of the original sharp bound one.

## Lean bridge

```lean
import OMAStatements.S_oeis_a402155

namespace OMA.RotorPotential
open OMA.S_oeis_a402155
open Finset
abbrev Point := ℤ × ℤ
def source : Point := (0,1)
def Harmonic (h : Point → ℝ) : Prop :=
  ∀ v, v.2 ≠ 0 →
    h (v + (0,-1)) + h (v + (1,0)) + h (v + (0,1)) + h (v + (-1,0)) = 4 * h v

def weight (h : Point → ℝ) (v : Point) (r : ℕ) : ℝ :=
  if r = 0 then 0 else if r = 1 then h (v + (0,-1)) - h v
  else if r = 2 then h (v + (0,-1)) + h (v + (1,0)) - 2*h v
  else h v - h (v + (-1,0))

theorem rot_step (t : ℕ) : st (t+1) = step (st t) := Function.iterate_succ_apply' _ _ _

theorem phase_lt (t : ℕ) (v : Point) : (st t).rot v < 4 := by
  induction t with
  | zero => norm_num [st, init]
  | succ t ih =>
    rw [rot_step, step]
    split_ifs with h
    · exact ih
    · by_cases hv : v = (st t).pos
      · subst v
        simp [Function.update_self, Nat.mod_lt]
      · simpa [Function.update_of_ne hv] using ih

theorem weight_change {h : Point → ℝ} (hh : Harmonic h) (v : Point) (hv : v.2 ≠ 0)
    (r : ℕ) (hr : r < 4) :
    weight h v ((r+1)%4) - weight h v r = h (v + dir r) - h v := by
  have he := hh v hv
  interval_cases r <;> norm_num [weight, dir] <;> linarith

noncomputable def past (h : Point → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ range t, if (st i).pos.2 = 0 then h (st i).pos - h source else 0

theorem finite_time_balance {h : Point → ℝ} (hh : Harmonic h) (t : ℕ) (V : Finset Point)
    (hV : ∀ j < t, (st j).pos.2 ≠ 0 → (st j).pos ∈ V) :
    h (st t).pos - h source + past h t = ∑ v ∈ V, weight h v ((st t).rot v) := by
  induction t with
  | zero => simp [past, st, init, source, weight]
  | succ t ih =>
    have hv₀ := hV t (by omega)
    have ih' := ih (fun j hj => hV j (by omega))
    rw [rot_step]
    have hp : past h (t + 1) = past h t +
        (if (st t).pos.2 = 0 then h (st t).pos - h source else 0) := by
      simp [past, sum_range_succ]
    rw [hp]
    by_cases hz : (st t).pos.2 = 0
    · simp [step, hz, source] at ih' ⊢
      linarith
    · have hv := hv₀ hz
      simp only [step, if_neg hz, add_zero]
      rw [← sum_erase_add _ _ hv] at ih' ⊢
      have hs : ∑ v ∈ V.erase (st t).pos,
          weight h v ((Function.update (st t).rot (st t).pos (((st t).rot (st t).pos + 1) % 4)) v) =
          ∑ v ∈ V.erase (st t).pos, weight h v ((st t).rot v) := by
        apply sum_congr rfl
        intro v hv'
        rw [Function.update_of_ne (mem_erase.mp hv').1]
      rw [hs, Function.update_self]
      have hc := weight_change hh (st t).pos hz _ (phase_lt t (st t).pos)
      linarith


abbrev axis (t : ℕ) : Prop := (st t).pos.2 = 0

instance : DecidablePred axis := fun t => inferInstanceAs (Decidable ((st t).pos.2 = 0))

theorem indexed_past (h : Point → ℝ) (t : ℕ) :
    past h t = ∑ j ∈ Icc 1 (Nat.count axis t), (h (a j, 0) - h source) := by
  induction t with
  | zero => simp [past]
  | succ t ih =>
    rw [show past h (t+1) = past h t + (if axis t then h (st t).pos - h source else 0) by
      by_cases hz : (st t).pos.2 = 0 <;> simp [past, axis, hz, sum_range_succ]]
    rw [ih, Nat.count_succ]
    by_cases hz : axis t
    · simp only [if_pos hz]
      rw [sum_Icc_succ_top (by omega : 1 ≤ Nat.count axis t + 1)]
      congr 2
      have ha : a (Nat.count axis t + 1) = (st t).pos.1 := by
        unfold a
        simp only [Nat.add_sub_cancel]
        exact congrArg (fun k => (st k).pos.1) (Nat.nth_count hz)
      rw [ha]
      exact congrArg h (Prod.ext rfl hz)
    · simp [hz]

theorem count_as_sum (N : ℕ) (m : ℤ) :
    (c N m : ℝ) = ∑ n ∈ Icc 1 N, (if a n = m then (1:ℝ) else 0) := by
  classical
  simp [c]



theorem height_nonnegative (t : ℕ) : 0 ≤ (st t).pos.2 := by
  induction t with
  | zero => norm_num [st, init]
  | succ t ih =>
    rw [rot_step, step]
    split_ifs with hz
    · norm_num
    · have hdir (r : ℕ) : -1 ≤ (dir r).2 := by
        unfold dir
        split_ifs <;> norm_num
      change 0 ≤ (st t).pos.2 + (dir _).2
      have := hdir ((st t).rot (st t).pos)
      omega

def dipole (m x : ℤ) : ℝ :=
  (if x = m then (1:ℝ) else 0) - (if x = -m then (1:ℝ) else 0)

theorem count_dipole (m : ℤ) (N : ℕ) :
    (c N m : ℝ) - (c N (-m) : ℝ) = ∑ n ∈ Icc 1 N, dipole m (a n) := by
  simp only [count_as_sum, dipole, sum_sub_distrib]

/-- A bound for the rotor sums controls every indexed landing prefix. -/
theorem count_bound_of_weights (m : ℤ) (h : Point → ℝ) (hh : Harmonic h)
    (hsrc : h source = 0) (hbd : ∀ x, h (x,0) = dipole m x)
    (B : ℝ) (hB : 0 ≤ B)
    (henv : ∀ (V : Finset Point) (r : Point → ℕ), (∀ v ∈ V, 0 < v.2) →
      |∑ v ∈ V, weight h v (r v)| ≤ B) (N : ℕ) :
    |(c N m : ℝ) - (c N (-m) : ℝ)| ≤ B := by
  rw [count_dipole]
  induction N with
  | zero => simpa
  | succ n ih =>
    by_cases hz : Nat.nth axis n = 0
    · have ha : a (n+1) = 0 := by
        unfold a
        simp only [Nat.add_sub_cancel]
        change (st (Nat.nth axis n)).pos.1 = 0
        rw [hz]
        rfl
      rw [sum_Icc_succ_top (by omega), ha]
      have hd : dipole m 0 = 0 := by by_cases hm : m = 0 <;> simp [dipole, hm, eq_comm]
      simpa only [hd, add_zero] using ih
    · let j := Nat.nth axis n
      have hj : axis j := Nat.nth_mem_of_ne_zero hz
      have hend : (st (j+1)).pos = source := by
        rw [rot_step]
        simp [step, show (st j).pos.2 = 0 from hj, source]
      have hc : Nat.count axis (j+1) = n+1 :=
        Nat.count_nth_succ (fun hf => Nat.lt_card_toFinset_of_nth_ne_zero hz hf)
      let V := (((range (j+1)).image (fun i => (st i).pos)).filter (fun v => 0 < v.2))
      have hV : ∀ i < j+1, (st i).pos.2 ≠ 0 → (st i).pos ∈ V := by
        intro i hi hy
        apply mem_filter.mpr
        exact ⟨mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩, lt_of_le_of_ne (height_nonnegative i) (Ne.symm hy)⟩
      have he := finite_time_balance hh (j+1) V hV
      rw [hend, sub_self, zero_add, indexed_past, hc] at he
      simp only [hbd, hsrc, sub_zero] at he
      rw [he]
      exact henv V _ fun v hv => (mem_filter.mp hv).2


abbrev departed (v : Point) (j : ℕ) : Prop := (st j).pos = v

def visits (v : Point) (t : ℕ) : ℕ := Nat.count (departed v) t

theorem phase_eq_visits (v : Point) (hy : v.2 ≠ 0) (t : ℕ) :
    (st t).rot v = visits v t % 4 := by
  induction t with
  | zero => simp [st, init, visits]
  | succ t ih =>
    rw [rot_step, step]
    have hv : visits v (t+1) = visits v t + (if (st t).pos = v then 1 else 0) := by
      simp only [visits, Nat.count_succ, departed]
    rw [hv]
    by_cases hp : (st t).pos = v
    · simp [hp, hy, ih, Nat.add_mod]
    · simp [hp]
      split_ifs with hz <;> simpa [Function.update_of_ne (Ne.symm hp)] using ih

abbrev southDeparture (v : Point) (j : ℕ) : Prop := (st j).pos = v ∧ (st j).rot v = 0

theorem south_visits (v : Point) (hy : v.2 ≠ 0) (t : ℕ) :
    Nat.count (southDeparture v) t = (visits v t + 3)/4 := by
  induction t with
  | zero => simp [visits]
  | succ t ih =>
    rw [Nat.count_succ, ih]
    unfold visits at *
    rw [Nat.count_succ]
    by_cases hp : (st t).pos = v
    · simp only [southDeparture, departed, hp, true_and, if_true]
      have h := phase_eq_visits v hy t
      unfold visits at h
      rw [h]
      split_ifs <;> omega
    · simp [southDeparture, departed, hp]

theorem next_on_axis (x : ℤ) (t : ℕ) :
    (st (t+1)).pos = (x,0) ↔ southDeparture (x,1) t := by
  rw [rot_step, step]
  unfold southDeparture
  by_cases hz : (st t).pos.2 = 0
  · have hn : (st t).pos ≠ (x,1) := by
      intro he
      simp [he] at hz
    simp [hz, hn]
  · simp only [if_neg hz]
    have hp := height_nonnegative t
    have hr := phase_lt t (st t).pos
    generalize he : (st t).rot (st t).pos = d at *
    interval_cases d <;> norm_num [dir, Prod.ext_iff] at * <;>
      constructor <;> intro H
    all_goals first | omega | (have epos : (st t).pos = (x,1) := Prod.ext (by omega) (by omega)
                               rw [epos] at he
                               simp [epos, he] at *)

theorem c_succ (n : ℕ) (x : ℤ) :
    c (n+1) x = c n x + (if a (n+1) = x then 1 else 0) := by
  have H := sum_Icc_succ_top (by omega : 1 ≤ n+1)
    (fun j => (if a j = x then (1:ℝ) else 0))
  rw [← count_as_sum, ← count_as_sum] at H
  split_ifs at * <;> exact_mod_cast H

theorem counted_boundary (x : ℤ) (t : ℕ) :
    c (Nat.count axis t) x = Nat.count (fun i => (st i).pos = (x,0)) t := by
  induction t with
  | zero => simp [c]
  | succ t ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases hz : axis t
    · simp only [if_pos hz, c_succ, ih]
      have ha : a (Nat.count axis t + 1) = (st t).pos.1 := by
        unfold a
        simp only [Nat.add_sub_cancel]
        exact congrArg (fun k => (st k).pos.1) (Nat.nth_count hz)
      simp [ha, Prod.ext_iff, show (st t).pos.2 = 0 from hz]
    · have hn : (st t).pos ≠ (x,0) := fun h => hz (congrArg Prod.snd h)
      simp [hz, hn, ih]

theorem counted_south (x : ℤ) (t : ℕ) :
    c (Nat.count axis (t+1)) x = (visits (x,1) t + 3)/4 := by
  rw [counted_boundary, ← south_visits (x,1) (by decide : (1:ℤ) ≠ 0)]
  induction t with
  | zero => simp [Nat.count_succ, st, init]
  | succ t ih =>
    rw [Nat.count_succ, Nat.count_succ (southDeparture _), ih]
    simp only [next_on_axis]

end OMA.RotorPotential

```

## Interval certificate

```python
"""Validated finite row sum for A402155. Requires python-flint 0.9.0."""
from flint import acb, arb, ctx, fmpq
ctx.prec = 100
L, Y = 32768, 2048
zero = arb(0)
import sys
if len(sys.argv)>1: L,Y=map(int,sys.argv[1:])
spectrum, decay = [], []
for k in range(L):
    s, c = arb.sin_cos_pi_fmpq(fmpq(2*k,L))
    a = 2-c
    decay.append(1/(a+((1-c)*(3-c)).sqrt()))
    spectrum.append(-2*s)
def row():
    return [v.real for v in acb.dft((acb(0,w) for w in spectrum),inverse=True)]
prev = [zero]*L
prev[1], prev[-1] = arb(1), arb(-1)
hi, lo = arb(0), arb(0)
for y in range(1,Y+1):
    spectrum = [w*r for w,r in zip(spectrum,decay)]
    cur = row()
    for x in range(L):
        south = prev[x]-cur[x]
        se = south+cur[(x+1)%L]-cur[x]
        opposite_w = cur[x]-cur[x-1]
        hi += zero.max(south).max(se).max(opposite_w)
        lo += zero.min(south).min(se).min(opposite_w)
    if y==1:
        approximants = {-1: (-69765,-39531,-19765), 0: (0,30235,30235), 1: (69765,50000,30235)}
        for x,triple in approximants.items():
            weights = (prev[x]-cur[x], prev[x]+cur[(x+1)%L]-2*cur[x],cur[x]-cur[x-1])
            for w,k in zip(weights,triple):
                assert abs(w-arb(k)/100000)+arb(1000)/(L-2)**2 < arb(1)/100000
        print('certified bottom-row weights',flush=True)
    prev = cur
print('period and rows:',L,Y)
print('sum of maxima:',hi)
print('sum of minima:',lo)
assert hi < arb(2167)/1000 and lo > -arb(2272)/1000
error=arb(63)/(2*(Y-1))+arb(3000)*Y/(L-2)**2
assert error < arb(22)/1000
assert hi+error < arb(2189)/1000 and lo-error > -arb(2294)/1000
print('analytical correction:',error)
print('validated global one-sided envelopes:',(hi+error).upper(),(lo-error).lower())

```
