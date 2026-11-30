import OMAReductions.R_oeis_a065075_R1
import Rows101
import Rows201
import Rows301
import Rows401
import Rows501
import Rows601
import Rows701
import Rows801
import Rows901
import Rows1001
import Rows1101
import Rows1201
import Rows1301
import Rows1401
import Rows1501
import Rows1601
import Rows1701
import Rows1801
import Rows1901

namespace OMA.A065075Modular
private def fastDigit (t : ℕ) := t - 9*(t/10+t/100+t/1000+t/10000+t/100000)
private abbrev V := ℕ → ℕ → ℕ → ℕ → Bool
private def Rules (v : V) : Prop :=
  (∀ d b t, v d b 0 t = (decide (t<1000000) && (fastDigit t == b))) ∧
  (∀ d b f t, v d b (f+1) t = if t<1000000 then
      (if fastDigit t=b then true else v d b f (t+(d+fastDigit t))) else false)
private theorem unique {v w : V} (h : Rules v) (k : Rules w) : v=w := by
  funext d b f t
  induction f generalizing t with
  | zero => rw [h.1,k.1]
  | succ f ih => rw [h.2,k.2,ih]
private def RowWith (v : V) (m : ℕ) :=
  ∃ h : Fin 223, ∃ f : Fin 263, (0<h.val && 9*h.val ≤ m &&
    (List.range (9*(h.val+6)+1)).all
      (fun t => t%3==0 || v (9*h.val) (m-9*h.val) f.val t)) = true

open Lean Elab Term in
elab "parentVisit" : term => do
  let nm := Name.mkStr (Name.mkStr (Name.mkStr ((Name.mkStr (Name.mkStr (Name.mkStr .anonymous "_private") "OMAReductions") "R_oeis_a065075_R1").num 0) "OMA") "R_oeis_a065075_R1") "visit"
  return mkConst nm
open Lean Elab Term in
elab "batchVisit%" n:num : term => do
  let nm := Name.mkStr ((Name.mkStr (Name.mkStr .anonymous "_private") ("Rows"++toString n.getNat)).num 0) "visit"
  return mkConst nm
private abbrev Row := RowWith parentVisit
private theorem parentRules : Rules parentVisit := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

private theorem g101 (r : ℕ) (hr : r<100) (hu : (101+r)%3≠0) : Row (101+r) := by
  have h := OMA.Digit65.g101 r hr hu
  change RowWith (batchVisit% 101) (101+r) at h
  have e : (batchVisit% 101) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g201 (r : ℕ) (hr : r<100) (hu : (201+r)%3≠0) : Row (201+r) := by
  have h := OMA.Digit65.g201 r hr hu
  change RowWith (batchVisit% 201) (201+r) at h
  have e : (batchVisit% 201) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g301 (r : ℕ) (hr : r<100) (hu : (301+r)%3≠0) : Row (301+r) := by
  have h := OMA.Digit65.g301 r hr hu
  change RowWith (batchVisit% 301) (301+r) at h
  have e : (batchVisit% 301) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g401 (r : ℕ) (hr : r<100) (hu : (401+r)%3≠0) : Row (401+r) := by
  have h := OMA.Digit65.g401 r hr hu
  change RowWith (batchVisit% 401) (401+r) at h
  have e : (batchVisit% 401) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g501 (r : ℕ) (hr : r<100) (hu : (501+r)%3≠0) : Row (501+r) := by
  have h := OMA.Digit65.g501 r hr hu
  change RowWith (batchVisit% 501) (501+r) at h
  have e : (batchVisit% 501) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g601 (r : ℕ) (hr : r<100) (hu : (601+r)%3≠0) : Row (601+r) := by
  have h := OMA.Digit65.g601 r hr hu
  change RowWith (batchVisit% 601) (601+r) at h
  have e : (batchVisit% 601) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g701 (r : ℕ) (hr : r<100) (hu : (701+r)%3≠0) : Row (701+r) := by
  have h := OMA.Digit65.g701 r hr hu
  change RowWith (batchVisit% 701) (701+r) at h
  have e : (batchVisit% 701) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g801 (r : ℕ) (hr : r<100) (hu : (801+r)%3≠0) : Row (801+r) := by
  have h := OMA.Digit65.g801 r hr hu
  change RowWith (batchVisit% 801) (801+r) at h
  have e : (batchVisit% 801) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g901 (r : ℕ) (hr : r<100) (hu : (901+r)%3≠0) : Row (901+r) := by
  have h := OMA.Digit65.g901 r hr hu
  change RowWith (batchVisit% 901) (901+r) at h
  have e : (batchVisit% 901) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g1001 (r : ℕ) (hr : r<100) (hu : (1001+r)%3≠0) : Row (1001+r) := by
  have h := OMA.Digit65.g1001 r hr hu
  change RowWith (batchVisit% 1001) (1001+r) at h
  have e : (batchVisit% 1001) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g1101 (r : ℕ) (hr : r<100) (hu : (1101+r)%3≠0) : Row (1101+r) := by
  have h := OMA.Digit65.g1101 r hr hu
  change RowWith (batchVisit% 1101) (1101+r) at h
  have e : (batchVisit% 1101) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g1201 (r : ℕ) (hr : r<100) (hu : (1201+r)%3≠0) : Row (1201+r) := by
  have h := OMA.Digit65.g1201 r hr hu
  change RowWith (batchVisit% 1201) (1201+r) at h
  have e : (batchVisit% 1201) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g1301 (r : ℕ) (hr : r<100) (hu : (1301+r)%3≠0) : Row (1301+r) := by
  have h := OMA.Digit65.g1301 r hr hu
  change RowWith (batchVisit% 1301) (1301+r) at h
  have e : (batchVisit% 1301) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g1401 (r : ℕ) (hr : r<100) (hu : (1401+r)%3≠0) : Row (1401+r) := by
  have h := OMA.Digit65.g1401 r hr hu
  change RowWith (batchVisit% 1401) (1401+r) at h
  have e : (batchVisit% 1401) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g1501 (r : ℕ) (hr : r<100) (hu : (1501+r)%3≠0) : Row (1501+r) := by
  have h := OMA.Digit65.g1501 r hr hu
  change RowWith (batchVisit% 1501) (1501+r) at h
  have e : (batchVisit% 1501) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g1601 (r : ℕ) (hr : r<100) (hu : (1601+r)%3≠0) : Row (1601+r) := by
  have h := OMA.Digit65.g1601 r hr hu
  change RowWith (batchVisit% 1601) (1601+r) at h
  have e : (batchVisit% 1601) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g1701 (r : ℕ) (hr : r<100) (hu : (1701+r)%3≠0) : Row (1701+r) := by
  have h := OMA.Digit65.g1701 r hr hu
  change RowWith (batchVisit% 1701) (1701+r) at h
  have e : (batchVisit% 1701) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g1801 (r : ℕ) (hr : r<100) (hu : (1801+r)%3≠0) : Row (1801+r) := by
  have h := OMA.Digit65.g1801 r hr hu
  change RowWith (batchVisit% 1801) (1801+r) at h
  have e : (batchVisit% 1801) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

private theorem g1901 (r : ℕ) (hr : r<100) (hu : (1901+r)%3≠0) : Row (1901+r) := by
  have h := OMA.Digit65.g1901 r hr hu
  change RowWith (batchVisit% 1901) (1901+r) at h
  have e : (batchVisit% 1901) = parentVisit :=
    unique ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ parentRules
  rw [e] at h
  exact h

theorem finite_coverage : OMA.R_oeis_a065075_R1.H1 := by
  intro m hm hu
  change Row m.val
  have useBlock (lo : ℕ) (hlo : lo ≤ m.val) (hi : m.val < lo+100)
      (block : (r : ℕ) → r<100 → (lo+r)%3≠0 → Row (lo+r)) : Row m.val := by
    have he : lo+(m.val-lo) = m.val := by omega
    have out := block (m.val-lo) (by omega) (by simpa only [he] using hu)
    simpa only [he] using out
  by_cases h101 : m.val < 201
  · exact useBlock 101 (by omega) h101 g101
  by_cases h201 : m.val < 301
  · exact useBlock 201 (by omega) h201 g201
  by_cases h301 : m.val < 401
  · exact useBlock 301 (by omega) h301 g301
  by_cases h401 : m.val < 501
  · exact useBlock 401 (by omega) h401 g401
  by_cases h501 : m.val < 601
  · exact useBlock 501 (by omega) h501 g501
  by_cases h601 : m.val < 701
  · exact useBlock 601 (by omega) h601 g601
  by_cases h701 : m.val < 801
  · exact useBlock 701 (by omega) h701 g701
  by_cases h801 : m.val < 901
  · exact useBlock 801 (by omega) h801 g801
  by_cases h901 : m.val < 1001
  · exact useBlock 901 (by omega) h901 g901
  by_cases h1001 : m.val < 1101
  · exact useBlock 1001 (by omega) h1001 g1001
  by_cases h1101 : m.val < 1201
  · exact useBlock 1101 (by omega) h1101 g1101
  by_cases h1201 : m.val < 1301
  · exact useBlock 1201 (by omega) h1201 g1201
  by_cases h1301 : m.val < 1401
  · exact useBlock 1301 (by omega) h1301 g1301
  by_cases h1401 : m.val < 1501
  · exact useBlock 1401 (by omega) h1401 g1401
  by_cases h1501 : m.val < 1601
  · exact useBlock 1501 (by omega) h1501 g1501
  by_cases h1601 : m.val < 1701
  · exact useBlock 1601 (by omega) h1601 g1601
  by_cases h1701 : m.val < 1801
  · exact useBlock 1701 (by omega) h1701 g1701
  by_cases h1801 : m.val < 1901
  · exact useBlock 1801 (by omega) h1801 g1801
  exact useBlock 1901 (by omega) (by omega) g1901

end OMA.A065075Modular
#print axioms OMA.A065075Modular.finite_coverage
