import OMAReductions.R_oeis_a395970_R1

/-!
# An old prime can exclude the fresh square in A395970

For a fixed prefix, each old prime can be assigned a finite set of abstract
future slots. The union of the slots attached to the prime divisors of each
old value must have exactly the remaining degree at its index. If one owner
of q needs more slots than all the other primes occurring alongside q can
cover, one q-slot can be split away without changing the old degrees.
The next term can then be qp, where p is the previously unused prime.

H1 is this constructive augmentation principle. H2 restricts the original
tail question to prefixes with no dominant old prime. Earlier minimality is
essential for a universal extension claim.
-/

namespace OMA.R_oeis_a395970_R1_H3_R1

/-- A dominant old prime q supplies a strictly cheaper alternative qp to the fresh square. -/
def H1 : Prop :=
  let C := fun (a : ℕ → ℕ) (n v : ℕ) => ∃ l : List ℕ,
    let b := fun i : ℕ => l[i]?.getD 1
    let d := fun i : ℕ => ((Finset.range (l.length+2)).filter
      (fun j => j ≠ i ∧ 1 < (b j).gcd (b i))).card
    n+1 ≤ l.length ∧ (∀ i : Fin l.length, 0 < b i ∧ ¬ (b i).Prime) ∧
    (∀ i : Fin (n+1), b i = if i.val = n then v else a i) ∧
    (∀ i : Fin l.length, d i ≤ i) ∧ (∀ i : Fin (n+1), d i = i)
  let D := fun (a : ℕ → ℕ) (n q : ℕ) =>
    let O := (Finset.range n).filter (fun i => q ∈ (a i).primeFactors)
    let R := (O.biUnion (fun i => (a i).primeFactors)).erase q
    let d := fun i => i - ((Finset.range n).filter (fun j => j ≠ i ∧ 1 < (a j).gcd (a i))).card
    ∃ i ∈ O, ∃ cap : ℕ → ℕ,
      (∀ r ∈ R, ∃ j < n, r ∈ (a j).primeFactors ∧ d j ≤ cap r) ∧ (∑ r ∈ R, cap r) < d i
  ∀ (a : ℕ → ℕ) (n p q : ℕ), p.Prime → q < p →
    (∀ i < n, ¬ p ∣ a i) → D a n q → C a n (p^2) → C a n (q*p)

/-- The remaining case consists of prefixes at which every old-prime capacity bound fails. -/
def H2 : Prop :=
  let C := fun (a : ℕ → ℕ) (n v : ℕ) => ∃ l : List ℕ,
    let b := fun i : ℕ => l[i]?.getD 1
    let d := fun i : ℕ => ((Finset.range (l.length+2)).filter
      (fun j => j ≠ i ∧ 1 < (b j).gcd (b i))).card
    n+1 ≤ l.length ∧ (∀ i : Fin l.length, 0 < b i ∧ ¬ (b i).Prime) ∧
    (∀ i : Fin (n+1), b i = if i.val = n then v else a i) ∧
    (∀ i : Fin l.length, d i ≤ i) ∧ (∀ i : Fin (n+1), d i = i)
  let D := fun (a : ℕ → ℕ) (n q : ℕ) =>
    let O := (Finset.range n).filter (fun i => q ∈ (a i).primeFactors)
    let R := (O.biUnion (fun i => (a i).primeFactors)).erase q
    let d := fun i => i - ((Finset.range n).filter (fun j => j ≠ i ∧ 1 < (a j).gcd (a i))).card
    ∃ i ∈ O, ∃ cap : ℕ → ℕ,
      (∀ r ∈ R, ∃ j < n, r ∈ (a j).primeFactors ∧ d j ≤ cap r) ∧ (∑ r ∈ R, cap r) < d i
  ∀ n, 40 ≤ n → ∀ (a : ℕ → ℕ) (p : ℕ), p.Prime →
    (∀ i < n, ∀ w < a i, ¬ C a i w) →
    (∀ q, q.Prime → ((∃ i < n, q ∣ a i) ↔ q < p)) →
    (∀ q < p, ¬ D a n q) → C a n (p^2) → ∃ v < p^2, C a n v

theorem main : H1 → H2 → OMA.R_oeis_a395970_R1.H3 := by
  intro h1 h2 n hn a p hp hmin hpr hc
  let D := fun (a : ℕ → ℕ) (n q : ℕ) =>
    let O := (Finset.range n).filter (fun i => q ∈ (a i).primeFactors)
    let R := (O.biUnion (fun i => (a i).primeFactors)).erase q
    let d := fun i => i - ((Finset.range n).filter (fun j => j ≠ i ∧ 1 < (a j).gcd (a i))).card
    ∃ i ∈ O, ∃ cap : ℕ → ℕ,
      (∀ r ∈ R, ∃ j < n, r ∈ (a j).primeFactors ∧ d j ≤ cap r) ∧ (∑ r ∈ R, cap r) < d i
  by_cases he : ∃ q < p, D a n q
  · obtain ⟨q,hq,hd⟩ := he
    have hfresh : ∀ i < n, ¬ p ∣ a i := fun i hi hd => (lt_irrefl p) ((hpr p hp).mp ⟨i,hi,hd⟩)
    exact ⟨q*p,by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right hq hp.pos,h1 a n p q hp hq hfresh hd hc⟩
  · exact h2 n hn a p hp hmin hpr (fun q hq hd => he ⟨q,hq,hd⟩) hc

end OMA.R_oeis_a395970_R1_H3_R1
