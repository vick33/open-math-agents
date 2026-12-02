import Mathlib
open Finset
namespace AdmissibleClusterCharge

/-- Deleting the entries in one residue option uses at least its full demand. -/
theorem one_option {α : Type*} (forced deleted : Finset α)
    (hsub : forced ⊆ deleted) (weight : α → ℕ) (unit demand : ℕ)
    (hcost : demand ≤ forced.card * unit)
    (hw : ∀ i ∈ forced, unit ≤ weight i) :
    demand ≤ ∑ i ∈ deleted, weight i := by
  calc demand ≤ forced.card * unit := hcost
       _ = ∑ _i ∈ forced, unit := by simp
       _ ≤ ∑ i ∈ forced, weight i := Finset.sum_le_sum hw
       _ ≤ ∑ i ∈ deleted, weight i :=
         Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros;omega)

/-- A budget unable to cover the sum of demands rules out every deletion choice. -/
theorem dual_prune {α β : Type*} (constraints : Finset β) (deleted : Finset α)
    (cost : β → α → ℕ) (demand : β → ℕ) (budgetCap : ℕ)
    (hneed : ∀ p ∈ constraints, demand p ≤ ∑ i ∈ deleted, cost p i)
    (hcap : (∑ i ∈ deleted, ∑ p ∈ constraints, cost p i) ≤ budgetCap)
    (hprune : budgetCap < ∑ p ∈ constraints, demand p) : False := by
  have hh := Finset.sum_le_sum hneed
  rw [Finset.sum_comm] at hh
  omega

/-- Charging the ceiling of demand divided by the forced cost always suffices. -/
theorem ceiling_charge (demand cost : ℕ) (hc : 0 < cost) :
    demand ≤ cost * ((demand+cost-1)/cost) := by
  have h := Nat.mod_add_div (demand+cost-1) cost
  have hm := Nat.mod_lt (demand+cost-1) hc
  omega

end AdmissibleClusterCharge
#print axioms AdmissibleClusterCharge.one_option
#print axioms AdmissibleClusterCharge.dual_prune
#print axioms AdmissibleClusterCharge.ceiling_charge
