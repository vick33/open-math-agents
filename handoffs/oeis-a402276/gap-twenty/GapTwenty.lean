import Mathlib

namespace GapTwenty
open Finset

/-- Each pair of ordered points can be approached from the lower one in a single bounded step. -/
def connected (g : ℕ) (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x < y → ∃ z ∈ s, x < z ∧ z ≤ y ∧ z ≤ x+g

def admissible (s : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r < p, ∀ x ∈ s, x%p ≠ r

theorem crossing_forces_point {s : Finset ℕ} {g l u a b : ℕ}
    (hc : connected g s) (ha : a ∈ s) (hb : b ∈ s)
    (hal : a ≤ l) (hub : u ≤ b) (hgap : l+g < u) : ∃ z ∈ s, l < z ∧ z < u := by
  let left := s.filter (· ≤ l)
  have hl : left.Nonempty := ⟨a, mem_filter.mpr ⟨ha,hal⟩⟩
  let top := left.max' hl
  obtain ⟨hmem,ht⟩ : top ∈ s ∧ top ≤ l := mem_filter.mp (left.max'_mem hl)
  obtain ⟨z,hz,hz0,-,hzg⟩ := hc top hmem b hb (by omega)
  refine ⟨z,hz,?_,by omega⟩
  by_contra! hle
  have hh := left.le_max' z (mem_filter.mpr ⟨hz,hle⟩)
  omega

/-- Either exterior of the indicated gap contains too few candidate points. -/
theorem mandatory_window {host s : Finset ℕ} {g l u target : ℕ} (hsub : s ⊆ host)
    (hc : connected g s) (ht : target ≤ s.card) (hg : l+g < u)
    (hleft : (host.filter (· ≤ l)).card < target)
    (hright : (host.filter (u ≤ ·)).card < target) : ∃ z ∈ s, l < z ∧ z < u := by
  by_contra! hempty
  have hlo : ∃ a ∈ s, a ≤ l := by
    by_contra! h
    have hh : s ⊆ host.filter (u ≤ ·) :=
      fun x hx ↦ mem_filter.mpr ⟨hsub hx, by have := hempty x hx (h x hx); omega⟩
    have := card_le_card hh
    omega
  have hhi : ∃ b ∈ s, u ≤ b := by
    by_contra! h
    have hh : s ⊆ host.filter (· ≤ l) :=
      fun x hx ↦ mem_filter.mpr ⟨hsub hx, by by_contra! hn; have := hempty x hx hn; have := h x hx; omega⟩
    have := card_le_card hh
    omega
  obtain ⟨a,ha,hal⟩ := hlo
  obtain ⟨b,hb,hub⟩ := hhi
  obtain ⟨z,hz,hzl,hzu⟩ := crossing_forces_point hc ha hb hal hub hg
  have := hempty z hz hzl
  omega

theorem prime_gap : Nat.Prime 1129 ∧ Nat.Prime 1151 ∧
    ∀ x : ℕ, 1129 < x → x < 1151 → ¬x.Prime := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro x hx hy
  interval_cases x <;> norm_num

theorem early_bound : ((range 1130).filter Nat.Prime).card ≤ 566 := by
  let oddSet := (range 565).image (fun k : ℕ ↦ 2*k+1)
  have incl : (range 1130).filter Nat.Prime ⊆ insert 2 oddSet := by
    intro x hx
    obtain ⟨hx0, hp⟩ := mem_filter.mp hx
    have hx1 := mem_range.mp hx0
    by_cases h : x=2
    · simp [h]
    · obtain ⟨j,hj⟩ := hp.odd_of_ne_two h
      exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_range.mpr (by omega),by omega⟩)
  have hcard : oddSet.card ≤ 565 := by
    exact (card_image_le.trans (card_range 565).le)
  have hh := (card_le_card incl).trans (Finset.card_insert_le _ _)
  omega

theorem small_start {s : Finset ℕ} {a : ℕ} (hc : connected 20 s)
    (hp : ∀ x ∈ s, Nat.Prime x) (ha : a ∈ s) (hlo : a ≤ 1129) : s.card ≤ 566 := by
  have sub : s ⊆ (range 1130).filter Nat.Prime := by
    intro b hb
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hp b hb⟩
    by_contra! hn
    by_cases h : b < 1151
    · exact prime_gap.2.2 b (by omega) h (hp b hb)
    · obtain ⟨z,hz,hl,hr⟩ := crossing_forces_point hc ha hb hlo
        (show 1151 ≤ b by omega) (by decide : 1129+20 < 1151)
      exact prime_gap.2.2 z hl hr (hp z hz)
  exact (card_le_card sub).trans early_bound

theorem connected_subset (g k : ℕ) (s : Finset ℕ) (hc : connected g s) (hk : k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧ connected g t := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : k = s.card
    · exact ⟨s,subset_rfl,he.symm,hc⟩
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.max' hs
    have hm : m ∈ s := s.max'_mem hs
    have hconn : connected g (s.erase m) := by
      intro x hx y hy hxy
      obtain ⟨hyne,hys⟩ := mem_erase.mp hy
      obtain ⟨z,hz,hxz,hzy,hzg⟩ := hc x (mem_of_mem_erase hx) y hys hxy
      have hymax : y ≤ m := s.le_max' y hys
      exact ⟨z,mem_erase.mpr ⟨by omega,hz⟩,hxz,hzy,hzg⟩
    have hcard : k ≤ (s.erase m).card := by rw [card_erase_of_mem hm]; omega
    obtain ⟨t,ht,htk,htc⟩ := ih (s.erase m) (erase_ssubset hm) hconn hcard
    exact ⟨t,ht.trans (erase_subset _ _),htk,htc⟩

theorem large_primes_admissible {s : Finset ℕ} (hp : ∀ x ∈ s, Nat.Prime x)
    (hlo : ∀ x ∈ s, s.card < x) : admissible s := by
  intro p hprime
  by_cases h : p ≤ s.card
  · refine ⟨0,hprime.pos,?_⟩
    intro x hx hh
    have hdiv := Nat.dvd_of_mod_eq_zero hh
    have hne : p ≠ x := by have := hlo x hx; omega
    exact ((hp x hx).eq_one_or_self_of_dvd p hdiv).elim hprime.ne_one hne
  · by_contra! hh
    have sub : range p ⊆ s.image (· % p) := by
      intro r hr
      obtain ⟨x,hx,he⟩ := hh r (mem_range.mp hr)
      exact mem_image.mpr ⟨x,hx,he⟩
    have sz := (card_le_card sub).trans card_image_le
    simp at sz
    omega

/-- An admissible upper in this range is also an upper for actual prime clusters. -/
theorem actual_prime_upper (b : ℕ) (hlo : 566 ≤ b) (hhi : b+1 ≤ 1129)
    (upper : ∀ s, connected 20 s → admissible s → s.card ≤ b)
    (s : Finset ℕ) (conn : connected 20 s) (prime : ∀ x ∈ s, Nat.Prime x) :
    s.card ≤ b := by
  by_contra! h
  obtain ⟨t,hsub,hcard,ht⟩ := connected_subset 20 (b+1) s conn (by omega)
  have hp : ∀ x ∈ t, Nat.Prime x := fun x hx ↦ prime x (hsub hx)
  by_cases hs : ∃ a ∈ t, a ≤ 1129
  · obtain ⟨a,ha,hl⟩ := hs
    have := small_start ht hp ha hl
    omega
  · push Not at hs
    have ha := large_primes_admissible hp (by intro x hx; have := hs x hx; omega)
    have := upper t ht ha
    omega

end GapTwenty

#print axioms GapTwenty.mandatory_window
#print axioms GapTwenty.early_bound
#print axioms GapTwenty.actual_prime_upper
