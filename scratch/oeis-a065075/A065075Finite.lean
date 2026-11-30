import OMAReductions.R_oeis_a065075_R1
/-!
A bounded certificate for every admissible target 101..2000. Each row specifies
the number of leading nines and the maximum number of offset steps. The Lean kernel
evaluates the Boolean checker from the parent reduction. Credit: @vick33.
-/

namespace OMA.A065075Finite
open OMA.S_oeis_a065075
/-- Recover the Boolean checker carried by the public soundness theorem. -/
private def certified {check : ℕ → ℕ → ℕ → Bool}
    (_sound : ∀ {m h fuel : ℕ}, check m h fuel = true →
      ∃ n : ℕ, 1 ≤ n ∧ a065075 n=m) := check

private abbrev check := certified @OMA.R_oeis_a065075_R1.coverageCheck_sound
private def Row (m : ℕ) : Prop :=
  ∃ h : Fin 223, ∃ fuel : Fin 263, check m h.val fuel.val = true


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g101 : (r : ℕ) → r < 100 → (101+r)%3≠0 → Row (101+r)
  | 0, _, h => ⟨⟨10, by decide⟩, ⟨11, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 1, _, h => by omega
  | 2, _, h => ⟨⟨10, by decide⟩, ⟨11, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 3, _, h => ⟨⟨10, by decide⟩, ⟨18, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 4, _, h => by omega
  | 5, _, h => ⟨⟨10, by decide⟩, ⟨18, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 6, _, h => ⟨⟨10, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 7, _, h => by omega
  | 8, _, h => ⟨⟨11, by decide⟩, ⟨14, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 9, _, h => ⟨⟨11, by decide⟩, ⟨14, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 10, _, h => by omega
  | 11, _, h => ⟨⟨11, by decide⟩, ⟨14, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 12, _, h => ⟨⟨11, by decide⟩, ⟨15, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 13, _, h => by omega
  | 14, _, h => ⟨⟨11, by decide⟩, ⟨20, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 15, _, h => ⟨⟨11, by decide⟩, ⟨16, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 16, _, h => by omega
  | 17, _, h => ⟨⟨12, by decide⟩, ⟨25, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 18, _, h => ⟨⟨12, by decide⟩, ⟨17, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 19, _, h => by omega
  | 20, _, h => ⟨⟨12, by decide⟩, ⟨15, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 21, _, h => ⟨⟨12, by decide⟩, ⟨15, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 22, _, h => by omega
  | 23, _, h => ⟨⟨12, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 24, _, h => ⟨⟨12, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 25, _, h => by omega
  | 26, _, h => ⟨⟨12, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 27, _, h => ⟨⟨13, by decide⟩, ⟨25, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 28, _, h => by omega
  | 29, _, h => ⟨⟨13, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 30, _, h => ⟨⟨13, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 31, _, h => by omega
  | 32, _, h => ⟨⟨13, by decide⟩, ⟨49, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 33, _, h => ⟨⟨13, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 34, _, h => by omega
  | 35, _, h => ⟨⟨14, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 36, _, h => ⟨⟨14, by decide⟩, ⟨24, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 37, _, h => by omega
  | 38, _, h => ⟨⟨14, by decide⟩, ⟨19, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 39, _, h => ⟨⟨14, by decide⟩, ⟨19, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 40, _, h => by omega
  | 41, _, h => ⟨⟨14, by decide⟩, ⟨20, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 42, _, h => ⟨⟨14, by decide⟩, ⟨20, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 43, _, h => by omega
  | 44, _, h => ⟨⟨14, by decide⟩, ⟨21, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 45, _, h => ⟨⟨14, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 46, _, h => by omega
  | 47, _, h => ⟨⟨15, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 48, _, h => ⟨⟨15, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 49, _, h => by omega
  | 50, _, h => ⟨⟨15, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 51, _, h => ⟨⟨15, by decide⟩, ⟨57, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 52, _, h => by omega
  | 53, _, h => ⟨⟨15, by decide⟩, ⟨45, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 54, _, h => ⟨⟨15, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 55, _, h => by omega
  | 56, _, h => ⟨⟨16, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 57, _, h => ⟨⟨16, by decide⟩, ⟨24, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 58, _, h => by omega
  | 59, _, h => ⟨⟨16, by decide⟩, ⟨18, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 60, _, h => ⟨⟨16, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 61, _, h => by omega
  | 62, _, h => ⟨⟨16, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 63, _, h => ⟨⟨16, by decide⟩, ⟨67, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 64, _, h => by omega
  | 65, _, h => ⟨⟨17, by decide⟩, ⟨88, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 66, _, h => ⟨⟨17, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 67, _, h => by omega
  | 68, _, h => ⟨⟨17, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 69, _, h => ⟨⟨17, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 70, _, h => by omega
  | 71, _, h => ⟨⟨18, by decide⟩, ⟨83, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 72, _, h => ⟨⟨18, by decide⟩, ⟨58, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 73, _, h => by omega
  | 74, _, h => ⟨⟨18, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 75, _, h => ⟨⟨18, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 76, _, h => by omega
  | 77, _, h => ⟨⟨18, by decide⟩, ⟨18, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 78, _, h => ⟨⟨18, by decide⟩, ⟨19, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 79, _, h => by omega
  | 80, _, h => ⟨⟨18, by decide⟩, ⟨24, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 81, _, h => ⟨⟨19, by decide⟩, ⟨105, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 82, _, h => by omega
  | 83, _, h => ⟨⟨19, by decide⟩, ⟨21, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 84, _, h => ⟨⟨19, by decide⟩, ⟨18, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 85, _, h => by omega
  | 86, _, h => ⟨⟨19, by decide⟩, ⟨22, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 87, _, h => ⟨⟨19, by decide⟩, ⟨18, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 88, _, h => by omega
  | 89, _, h => ⟨⟨19, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 90, _, h => ⟨⟨19, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 91, _, h => by omega
  | 92, _, h => ⟨⟨20, by decide⟩, ⟨21, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 93, _, h => ⟨⟨20, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 94, _, h => by omega
  | 95, _, h => ⟨⟨20, by decide⟩, ⟨17, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 96, _, h => ⟨⟨20, by decide⟩, ⟨71, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 97, _, h => by omega
  | 98, _, h => ⟨⟨21, by decide⟩, ⟨20, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 99, _, h => ⟨⟨21, by decide⟩, ⟨16, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g201 : (r : ℕ) → r < 100 → (201+r)%3≠0 → Row (201+r)
  | 0, _, h => by omega
  | 1, _, h => ⟨⟨21, by decide⟩, ⟨16, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 2, _, h => ⟨⟨21, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 3, _, h => by omega
  | 4, _, h => ⟨⟨21, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 5, _, h => ⟨⟨21, by decide⟩, ⟨22, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 6, _, h => by omega
  | 7, _, h => ⟨⟨22, by decide⟩, ⟨70, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 8, _, h => ⟨⟨22, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 9, _, h => by omega
  | 10, _, h => ⟨⟨22, by decide⟩, ⟨15, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 11, _, h => ⟨⟨22, by decide⟩, ⟨15, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 12, _, h => by omega
  | 13, _, h => ⟨⟨22, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 14, _, h => ⟨⟨22, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 15, _, h => by omega
  | 16, _, h => ⟨⟨23, by decide⟩, ⟨50, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 17, _, h => ⟨⟨23, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 18, _, h => by omega
  | 19, _, h => ⟨⟨23, by decide⟩, ⟨16, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 20, _, h => ⟨⟨23, by decide⟩, ⟨16, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 21, _, h => by omega
  | 22, _, h => ⟨⟨23, by decide⟩, ⟨16, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 23, _, h => ⟨⟨23, by decide⟩, ⟨16, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 24, _, h => by omega
  | 25, _, h => ⟨⟨23, by decide⟩, ⟨17, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 26, _, h => ⟨⟨24, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 27, _, h => by omega
  | 28, _, h => ⟨⟨24, by decide⟩, ⟨59, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 29, _, h => ⟨⟨24, by decide⟩, ⟨101, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 30, _, h => by omega
  | 31, _, h => ⟨⟨24, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 32, _, h => ⟨⟨24, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 33, _, h => by omega
  | 34, _, h => ⟨⟨24, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 35, _, h => ⟨⟨24, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 36, _, h => by omega
  | 37, _, h => ⟨⟨25, by decide⟩, ⟨17, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 38, _, h => ⟨⟨25, by decide⟩, ⟨11, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 39, _, h => by omega
  | 40, _, h => ⟨⟨25, by decide⟩, ⟨14, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 41, _, h => ⟨⟨25, by decide⟩, ⟨15, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 42, _, h => by omega
  | 43, _, h => ⟨⟨25, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 44, _, h => ⟨⟨26, by decide⟩, ⟨57, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 45, _, h => by omega
  | 46, _, h => ⟨⟨26, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 47, _, h => ⟨⟨26, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 48, _, h => by omega
  | 49, _, h => ⟨⟨26, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 50, _, h => ⟨⟨26, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 51, _, h => by omega
  | 52, _, h => ⟨⟨27, by decide⟩, ⟨54, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 53, _, h => ⟨⟨27, by decide⟩, ⟨17, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 54, _, h => by omega
  | 55, _, h => ⟨⟨27, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 56, _, h => ⟨⟨27, by decide⟩, ⟨13, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 57, _, h => by omega
  | 58, _, h => ⟨⟨27, by decide⟩, ⟨17, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 59, _, h => ⟨⟨27, by decide⟩, ⟨24, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 60, _, h => by omega
  | 61, _, h => ⟨⟨27, by decide⟩, ⟨25, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 62, _, h => ⟨⟨28, by decide⟩, ⟨48, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 63, _, h => by omega
  | 64, _, h => ⟨⟨28, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 65, _, h => ⟨⟨28, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 66, _, h => by omega
  | 67, _, h => ⟨⟨28, by decide⟩, ⟨24, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 68, _, h => ⟨⟨28, by decide⟩, ⟨24, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 69, _, h => by omega
  | 70, _, h => ⟨⟨28, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 71, _, h => ⟨⟨29, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 72, _, h => by omega
  | 73, _, h => ⟨⟨29, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 74, _, h => ⟨⟨29, by decide⟩, ⟨16, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 75, _, h => by omega
  | 76, _, h => ⟨⟨29, by decide⟩, ⟨16, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 77, _, h => ⟨⟨29, by decide⟩, ⟨17, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 78, _, h => by omega
  | 79, _, h => ⟨⟨29, by decide⟩, ⟨17, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 80, _, h => ⟨⟨30, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 81, _, h => by omega
  | 82, _, h => ⟨⟨30, by decide⟩, ⟨21, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 83, _, h => ⟨⟨30, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 84, _, h => by omega
  | 85, _, h => ⟨⟨30, by decide⟩, ⟨20, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 86, _, h => ⟨⟨30, by decide⟩, ⟨25, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 87, _, h => by omega
  | 88, _, h => ⟨⟨30, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 89, _, h => ⟨⟨30, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 90, _, h => by omega
  | 91, _, h => ⟨⟨31, by decide⟩, ⟨101, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 92, _, h => ⟨⟨30, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 93, _, h => by omega
  | 94, _, h => ⟨⟨31, by decide⟩, ⟨45, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 95, _, h => ⟨⟨31, by decide⟩, ⟨64, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 96, _, h => by omega
  | 97, _, h => ⟨⟨31, by decide⟩, ⟨64, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 98, _, h => ⟨⟨32, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 99, _, h => by omega
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g301 : (r : ℕ) → r < 100 → (301+r)%3≠0 → Row (301+r)
  | 0, _, h => ⟨⟨32, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 1, _, h => ⟨⟨32, by decide⟩, ⟨21, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 2, _, h => by omega
  | 3, _, h => ⟨⟨32, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 4, _, h => ⟨⟨32, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 5, _, h => by omega
  | 6, _, h => ⟨⟨32, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 7, _, h => ⟨⟨32, by decide⟩, ⟨71, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 8, _, h => by omega
  | 9, _, h => ⟨⟨33, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 10, _, h => ⟨⟨33, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 11, _, h => by omega
  | 12, _, h => ⟨⟨33, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 13, _, h => ⟨⟨33, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 14, _, h => by omega
  | 15, _, h => ⟨⟨33, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 16, _, h => ⟨⟨34, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 17, _, h => by omega
  | 18, _, h => ⟨⟨34, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 19, _, h => ⟨⟨34, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 20, _, h => by omega
  | 21, _, h => ⟨⟨34, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 22, _, h => ⟨⟨34, by decide⟩, ⟨21, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 23, _, h => by omega
  | 24, _, h => ⟨⟨34, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 25, _, h => ⟨⟨34, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 26, _, h => by omega
  | 27, _, h => ⟨⟨34, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 28, _, h => ⟨⟨34, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 29, _, h => by omega
  | 30, _, h => ⟨⟨35, by decide⟩, ⟨48, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 31, _, h => ⟨⟨35, by decide⟩, ⟨78, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 32, _, h => by omega
  | 33, _, h => ⟨⟨36, by decide⟩, ⟨64, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 34, _, h => ⟨⟨35, by decide⟩, ⟨54, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 35, _, h => by omega
  | 36, _, h => ⟨⟨36, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 37, _, h => ⟨⟨36, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 38, _, h => by omega
  | 39, _, h => ⟨⟨36, by decide⟩, ⟨17, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 40, _, h => ⟨⟨36, by decide⟩, ⟨17, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 41, _, h => by omega
  | 42, _, h => ⟨⟨36, by decide⟩, ⟨24, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 43, _, h => ⟨⟨36, by decide⟩, ⟨21, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 44, _, h => by omega
  | 45, _, h => ⟨⟨37, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 46, _, h => ⟨⟨37, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 47, _, h => by omega
  | 48, _, h => ⟨⟨37, by decide⟩, ⟨24, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 49, _, h => ⟨⟨37, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 50, _, h => by omega
  | 51, _, h => ⟨⟨37, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 52, _, h => ⟨⟨38, by decide⟩, ⟨86, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 53, _, h => by omega
  | 54, _, h => ⟨⟨38, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 55, _, h => ⟨⟨38, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 56, _, h => by omega
  | 57, _, h => ⟨⟨38, by decide⟩, ⟨17, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 58, _, h => ⟨⟨38, by decide⟩, ⟨17, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 59, _, h => by omega
  | 60, _, h => ⟨⟨38, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 61, _, h => ⟨⟨38, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 62, _, h => by omega
  | 63, _, h => ⟨⟨39, by decide⟩, ⟨68, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 64, _, h => ⟨⟨39, by decide⟩, ⟨22, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 65, _, h => by omega
  | 66, _, h => ⟨⟨39, by decide⟩, ⟨19, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 67, _, h => ⟨⟨39, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 68, _, h => by omega
  | 69, _, h => ⟨⟨39, by decide⟩, ⟨22, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 70, _, h => ⟨⟨40, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 71, _, h => by omega
  | 72, _, h => ⟨⟨40, by decide⟩, ⟨21, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 73, _, h => ⟨⟨40, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 74, _, h => by omega
  | 75, _, h => ⟨⟨40, by decide⟩, ⟨12, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 76, _, h => ⟨⟨40, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 77, _, h => by omega
  | 78, _, h => ⟨⟨40, by decide⟩, ⟨20, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 79, _, h => ⟨⟨40, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 80, _, h => by omega
  | 81, _, h => ⟨⟨41, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 82, _, h => ⟨⟨41, by decide⟩, ⟨80, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 83, _, h => by omega
  | 84, _, h => ⟨⟨41, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 85, _, h => ⟨⟨41, by decide⟩, ⟨16, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 86, _, h => by omega
  | 87, _, h => ⟨⟨41, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 88, _, h => ⟨⟨41, by decide⟩, ⟨19, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 89, _, h => by omega
  | 90, _, h => ⟨⟨42, by decide⟩, ⟨92, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 91, _, h => ⟨⟨42, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 92, _, h => by omega
  | 93, _, h => ⟨⟨42, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 94, _, h => ⟨⟨42, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 95, _, h => by omega
  | 96, _, h => ⟨⟨42, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 97, _, h => ⟨⟨43, by decide⟩, ⟨52, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 98, _, h => by omega
  | 99, _, h => ⟨⟨43, by decide⟩, ⟨52, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g401 : (r : ℕ) → r < 100 → (401+r)%3≠0 → Row (401+r)
  | 0, _, h => ⟨⟨43, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 1, _, h => by omega
  | 2, _, h => ⟨⟨43, by decide⟩, ⟨20, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 3, _, h => ⟨⟨43, by decide⟩, ⟨19, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 4, _, h => by omega
  | 5, _, h => ⟨⟨43, by decide⟩, ⟨21, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 6, _, h => ⟨⟨44, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 7, _, h => by omega
  | 8, _, h => ⟨⟨44, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 9, _, h => ⟨⟨44, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 10, _, h => by omega
  | 11, _, h => ⟨⟨44, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 12, _, h => ⟨⟨44, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 13, _, h => by omega
  | 14, _, h => ⟨⟨44, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 15, _, h => ⟨⟨44, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 16, _, h => by omega
  | 17, _, h => ⟨⟨45, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 18, _, h => ⟨⟨45, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 19, _, h => by omega
  | 20, _, h => ⟨⟨45, by decide⟩, ⟨15, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 21, _, h => ⟨⟨45, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 22, _, h => by omega
  | 23, _, h => ⟨⟨45, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 24, _, h => ⟨⟨45, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 25, _, h => by omega
  | 26, _, h => ⟨⟨46, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 27, _, h => ⟨⟨46, by decide⟩, ⟨48, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 28, _, h => by omega
  | 29, _, h => ⟨⟨46, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 30, _, h => ⟨⟨46, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 31, _, h => by omega
  | 32, _, h => ⟨⟨46, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 33, _, h => ⟨⟨47, by decide⟩, ⟨48, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 34, _, h => by omega
  | 35, _, h => ⟨⟨47, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 36, _, h => ⟨⟨47, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 37, _, h => by omega
  | 38, _, h => ⟨⟨47, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 39, _, h => ⟨⟨47, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 40, _, h => by omega
  | 41, _, h => ⟨⟨47, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 42, _, h => ⟨⟨47, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 43, _, h => by omega
  | 44, _, h => ⟨⟨47, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 45, _, h => ⟨⟨48, by decide⟩, ⟨49, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 46, _, h => by omega
  | 47, _, h => ⟨⟨48, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 48, _, h => ⟨⟨48, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 49, _, h => by omega
  | 50, _, h => ⟨⟨48, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 51, _, h => ⟨⟨48, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 52, _, h => by omega
  | 53, _, h => ⟨⟨49, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 54, _, h => ⟨⟨49, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 55, _, h => by omega
  | 56, _, h => ⟨⟨49, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 57, _, h => ⟨⟨49, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 58, _, h => by omega
  | 59, _, h => ⟨⟨49, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 60, _, h => ⟨⟨49, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 61, _, h => by omega
  | 62, _, h => ⟨⟨50, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 63, _, h => ⟨⟨50, by decide⟩, ⟨48, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 64, _, h => by omega
  | 65, _, h => ⟨⟨50, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 66, _, h => ⟨⟨50, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 67, _, h => by omega
  | 68, _, h => ⟨⟨50, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 69, _, h => ⟨⟨50, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 70, _, h => by omega
  | 71, _, h => ⟨⟨51, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 72, _, h => ⟨⟨51, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 73, _, h => by omega
  | 74, _, h => ⟨⟨51, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 75, _, h => ⟨⟨51, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 76, _, h => by omega
  | 77, _, h => ⟨⟨51, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 78, _, h => ⟨⟨51, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 79, _, h => by omega
  | 80, _, h => ⟨⟨52, by decide⟩, ⟨70, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 81, _, h => ⟨⟨52, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 82, _, h => by omega
  | 83, _, h => ⟨⟨52, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 84, _, h => ⟨⟨52, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 85, _, h => by omega
  | 86, _, h => ⟨⟨52, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 87, _, h => ⟨⟨52, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 88, _, h => by omega
  | 89, _, h => ⟨⟨52, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 90, _, h => ⟨⟨52, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 91, _, h => by omega
  | 92, _, h => ⟨⟨52, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 93, _, h => ⟨⟨53, by decide⟩, ⟨138, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 94, _, h => by omega
  | 95, _, h => ⟨⟨53, by decide⟩, ⟨78, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 96, _, h => ⟨⟨54, by decide⟩, ⟨79, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 97, _, h => by omega
  | 98, _, h => ⟨⟨54, by decide⟩, ⟨61, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 99, _, h => ⟨⟨54, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g501 : (r : ℕ) → r < 100 → (501+r)%3≠0 → Row (501+r)
  | 0, _, h => by omega
  | 1, _, h => ⟨⟨54, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 2, _, h => ⟨⟨54, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 3, _, h => by omega
  | 4, _, h => ⟨⟨54, by decide⟩, ⟨52, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 5, _, h => ⟨⟨55, by decide⟩, ⟨60, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 6, _, h => by omega
  | 7, _, h => ⟨⟨55, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 8, _, h => ⟨⟨55, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 9, _, h => by omega
  | 10, _, h => ⟨⟨55, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 11, _, h => ⟨⟨55, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 12, _, h => by omega
  | 13, _, h => ⟨⟨55, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 14, _, h => ⟨⟨55, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 15, _, h => by omega
  | 16, _, h => ⟨⟨56, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 17, _, h => ⟨⟨56, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 18, _, h => by omega
  | 19, _, h => ⟨⟨56, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 20, _, h => ⟨⟨56, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 21, _, h => by omega
  | 22, _, h => ⟨⟨56, by decide⟩, ⟨18, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 23, _, h => ⟨⟨56, by decide⟩, ⟨18, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 24, _, h => by omega
  | 25, _, h => ⟨⟨57, by decide⟩, ⟨71, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 26, _, h => ⟨⟨57, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 27, _, h => by omega
  | 28, _, h => ⟨⟨57, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 29, _, h => ⟨⟨57, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 30, _, h => by omega
  | 31, _, h => ⟨⟨57, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 32, _, h => ⟨⟨57, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 33, _, h => by omega
  | 34, _, h => ⟨⟨58, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 35, _, h => ⟨⟨58, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 36, _, h => by omega
  | 37, _, h => ⟨⟨58, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 38, _, h => ⟨⟨58, by decide⟩, ⟨13, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 39, _, h => by omega
  | 40, _, h => ⟨⟨58, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 41, _, h => ⟨⟨58, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 42, _, h => by omega
  | 43, _, h => ⟨⟨58, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 44, _, h => ⟨⟨59, by decide⟩, ⟨78, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 45, _, h => by omega
  | 46, _, h => ⟨⟨59, by decide⟩, ⟨48, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 47, _, h => ⟨⟨59, by decide⟩, ⟨78, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 48, _, h => by omega
  | 49, _, h => ⟨⟨59, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 50, _, h => ⟨⟨59, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 51, _, h => by omega
  | 52, _, h => ⟨⟨60, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 53, _, h => ⟨⟨60, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 54, _, h => by omega
  | 55, _, h => ⟨⟨60, by decide⟩, ⟨13, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 56, _, h => ⟨⟨60, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 57, _, h => by omega
  | 58, _, h => ⟨⟨60, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 59, _, h => ⟨⟨60, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 60, _, h => by omega
  | 61, _, h => ⟨⟨61, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 62, _, h => ⟨⟨61, by decide⟩, ⟨70, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 63, _, h => by omega
  | 64, _, h => ⟨⟨61, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 65, _, h => ⟨⟨61, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 66, _, h => by omega
  | 67, _, h => ⟨⟨61, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 68, _, h => ⟨⟨61, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 69, _, h => by omega
  | 70, _, h => ⟨⟨62, by decide⟩, ⟨55, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 71, _, h => ⟨⟨62, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 72, _, h => by omega
  | 73, _, h => ⟨⟨62, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 74, _, h => ⟨⟨62, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 75, _, h => by omega
  | 76, _, h => ⟨⟨62, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 77, _, h => ⟨⟨62, by decide⟩, ⟨45, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 78, _, h => by omega
  | 79, _, h => ⟨⟨63, by decide⟩, ⟨69, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 80, _, h => ⟨⟨63, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 81, _, h => by omega
  | 82, _, h => ⟨⟨63, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 83, _, h => ⟨⟨63, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 84, _, h => by omega
  | 85, _, h => ⟨⟨63, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 86, _, h => ⟨⟨63, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 87, _, h => by omega
  | 88, _, h => ⟨⟨63, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 89, _, h => ⟨⟨64, by decide⟩, ⟨100, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 90, _, h => by omega
  | 91, _, h => ⟨⟨64, by decide⟩, ⟨134, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 92, _, h => ⟨⟨64, by decide⟩, ⟨62, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 93, _, h => by omega
  | 94, _, h => ⟨⟨64, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 95, _, h => ⟨⟨64, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 96, _, h => by omega
  | 97, _, h => ⟨⟨65, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 98, _, h => ⟨⟨65, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 99, _, h => by omega
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g601 : (r : ℕ) → r < 100 → (601+r)%3≠0 → Row (601+r)
  | 0, _, h => ⟨⟨65, by decide⟩, ⟨22, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 1, _, h => ⟨⟨65, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 2, _, h => by omega
  | 3, _, h => ⟨⟨65, by decide⟩, ⟨48, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 4, _, h => ⟨⟨65, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 5, _, h => by omega
  | 6, _, h => ⟨⟨66, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 7, _, h => ⟨⟨66, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 8, _, h => by omega
  | 9, _, h => ⟨⟨66, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 10, _, h => ⟨⟨66, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 11, _, h => by omega
  | 12, _, h => ⟨⟨66, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 13, _, h => ⟨⟨66, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 14, _, h => by omega
  | 15, _, h => ⟨⟨67, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 16, _, h => ⟨⟨67, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 17, _, h => by omega
  | 18, _, h => ⟨⟨67, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 19, _, h => ⟨⟨67, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 20, _, h => by omega
  | 21, _, h => ⟨⟨67, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 22, _, h => ⟨⟨67, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 23, _, h => by omega
  | 24, _, h => ⟨⟨68, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 25, _, h => ⟨⟨68, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 26, _, h => by omega
  | 27, _, h => ⟨⟨68, by decide⟩, ⟨50, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 28, _, h => ⟨⟨68, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 29, _, h => by omega
  | 30, _, h => ⟨⟨68, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 31, _, h => ⟨⟨68, by decide⟩, ⟨24, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 32, _, h => by omega
  | 33, _, h => ⟨⟨69, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 34, _, h => ⟨⟨69, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 35, _, h => by omega
  | 36, _, h => ⟨⟨69, by decide⟩, ⟨24, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 37, _, h => ⟨⟨69, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 38, _, h => by omega
  | 39, _, h => ⟨⟨69, by decide⟩, ⟨25, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 40, _, h => ⟨⟨69, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 41, _, h => by omega
  | 42, _, h => ⟨⟨69, by decide⟩, ⟨25, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 43, _, h => ⟨⟨70, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 44, _, h => by omega
  | 45, _, h => ⟨⟨70, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 46, _, h => ⟨⟨70, by decide⟩, ⟨54, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 47, _, h => by omega
  | 48, _, h => ⟨⟨70, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 49, _, h => ⟨⟨70, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 50, _, h => by omega
  | 51, _, h => ⟨⟨70, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 52, _, h => ⟨⟨70, by decide⟩, ⟨59, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 53, _, h => by omega
  | 54, _, h => ⟨⟨71, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 55, _, h => ⟨⟨71, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 56, _, h => by omega
  | 57, _, h => ⟨⟨71, by decide⟩, ⟨81, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 58, _, h => ⟨⟨71, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 59, _, h => by omega
  | 60, _, h => ⟨⟨71, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 61, _, h => ⟨⟨71, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 62, _, h => by omega
  | 63, _, h => ⟨⟨72, by decide⟩, ⟨107, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 64, _, h => ⟨⟨72, by decide⟩, ⟨57, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 65, _, h => by omega
  | 66, _, h => ⟨⟨72, by decide⟩, ⟨57, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 67, _, h => ⟨⟨72, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 68, _, h => by omega
  | 69, _, h => ⟨⟨73, by decide⟩, ⟨76, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 70, _, h => ⟨⟨73, by decide⟩, ⟨77, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 71, _, h => by omega
  | 72, _, h => ⟨⟨73, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 73, _, h => ⟨⟨73, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 74, _, h => by omega
  | 75, _, h => ⟨⟨73, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 76, _, h => ⟨⟨73, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 77, _, h => by omega
  | 78, _, h => ⟨⟨74, by decide⟩, ⟨146, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 79, _, h => ⟨⟨74, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 80, _, h => by omega
  | 81, _, h => ⟨⟨74, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 82, _, h => ⟨⟨74, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 83, _, h => by omega
  | 84, _, h => ⟨⟨74, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 85, _, h => ⟨⟨74, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 86, _, h => by omega
  | 87, _, h => ⟨⟨75, by decide⟩, ⟨101, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 88, _, h => ⟨⟨75, by decide⟩, ⟨88, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 89, _, h => by omega
  | 90, _, h => ⟨⟨75, by decide⟩, ⟨58, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 91, _, h => ⟨⟨75, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 92, _, h => by omega
  | 93, _, h => ⟨⟨75, by decide⟩, ⟨22, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 94, _, h => ⟨⟨75, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 95, _, h => by omega
  | 96, _, h => ⟨⟨76, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 97, _, h => ⟨⟨76, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 98, _, h => by omega
  | 99, _, h => ⟨⟨76, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g701 : (r : ℕ) → r < 100 → (701+r)%3≠0 → Row (701+r)
  | 0, _, h => ⟨⟨76, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 1, _, h => by omega
  | 2, _, h => ⟨⟨76, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 3, _, h => ⟨⟨76, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 4, _, h => by omega
  | 5, _, h => ⟨⟨77, by decide⟩, ⟨63, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 6, _, h => ⟨⟨77, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 7, _, h => by omega
  | 8, _, h => ⟨⟨77, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 9, _, h => ⟨⟨77, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 10, _, h => by omega
  | 11, _, h => ⟨⟨77, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 12, _, h => ⟨⟨77, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 13, _, h => by omega
  | 14, _, h => ⟨⟨78, by decide⟩, ⟨168, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 15, _, h => ⟨⟨78, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 16, _, h => by omega
  | 17, _, h => ⟨⟨78, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 18, _, h => ⟨⟨78, by decide⟩, ⟨20, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 19, _, h => by omega
  | 20, _, h => ⟨⟨78, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 21, _, h => ⟨⟨78, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 22, _, h => by omega
  | 23, _, h => ⟨⟨79, by decide⟩, ⟨138, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 24, _, h => ⟨⟨79, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 25, _, h => by omega
  | 26, _, h => ⟨⟨79, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 27, _, h => ⟨⟨79, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 28, _, h => by omega
  | 29, _, h => ⟨⟨79, by decide⟩, ⟨25, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 30, _, h => ⟨⟨79, by decide⟩, ⟨24, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 31, _, h => by omega
  | 32, _, h => ⟨⟨80, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 33, _, h => ⟨⟨80, by decide⟩, ⟨142, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 34, _, h => by omega
  | 35, _, h => ⟨⟨80, by decide⟩, ⟨12, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 36, _, h => ⟨⟨80, by decide⟩, ⟨24, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 37, _, h => by omega
  | 38, _, h => ⟨⟨80, by decide⟩, ⟨25, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 39, _, h => ⟨⟨80, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 40, _, h => by omega
  | 41, _, h => ⟨⟨80, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 42, _, h => ⟨⟨80, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 43, _, h => by omega
  | 44, _, h => ⟨⟨81, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 45, _, h => ⟨⟨81, by decide⟩, ⟨60, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 46, _, h => by omega
  | 47, _, h => ⟨⟨81, by decide⟩, ⟨78, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 48, _, h => ⟨⟨81, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 49, _, h => by omega
  | 50, _, h => ⟨⟨82, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 51, _, h => ⟨⟨82, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 52, _, h => by omega
  | 53, _, h => ⟨⟨82, by decide⟩, ⟨58, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 54, _, h => ⟨⟨82, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 55, _, h => by omega
  | 56, _, h => ⟨⟨82, by decide⟩, ⟨55, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 57, _, h => ⟨⟨82, by decide⟩, ⟨69, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 58, _, h => by omega
  | 59, _, h => ⟨⟨83, by decide⟩, ⟨147, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 60, _, h => ⟨⟨83, by decide⟩, ⟨69, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 61, _, h => by omega
  | 62, _, h => ⟨⟨83, by decide⟩, ⟨57, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 63, _, h => ⟨⟨83, by decide⟩, ⟨55, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 64, _, h => by omega
  | 65, _, h => ⟨⟨83, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 66, _, h => ⟨⟨83, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 67, _, h => by omega
  | 68, _, h => ⟨⟨84, by decide⟩, ⟨142, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 69, _, h => ⟨⟨84, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 70, _, h => by omega
  | 71, _, h => ⟨⟨84, by decide⟩, ⟨54, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 72, _, h => ⟨⟨84, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 73, _, h => by omega
  | 74, _, h => ⟨⟨84, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 75, _, h => ⟨⟨84, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 76, _, h => by omega
  | 77, _, h => ⟨⟨84, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 78, _, h => ⟨⟨84, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 79, _, h => by omega
  | 80, _, h => ⟨⟨85, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 81, _, h => ⟨⟨85, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 82, _, h => by omega
  | 83, _, h => ⟨⟨85, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 84, _, h => ⟨⟨85, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 85, _, h => by omega
  | 86, _, h => ⟨⟨86, by decide⟩, ⟨125, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 87, _, h => ⟨⟨85, by decide⟩, ⟨45, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 88, _, h => by omega
  | 89, _, h => ⟨⟨86, by decide⟩, ⟨78, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 90, _, h => ⟨⟨86, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 91, _, h => by omega
  | 92, _, h => ⟨⟨86, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 93, _, h => ⟨⟨86, by decide⟩, ⟨18, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 94, _, h => by omega
  | 95, _, h => ⟨⟨86, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 96, _, h => ⟨⟨87, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 97, _, h => by omega
  | 98, _, h => ⟨⟨87, by decide⟩, ⟨24, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 99, _, h => ⟨⟨87, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g801 : (r : ℕ) → r < 100 → (801+r)%3≠0 → Row (801+r)
  | 0, _, h => by omega
  | 1, _, h => ⟨⟨87, by decide⟩, ⟨68, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 2, _, h => ⟨⟨87, by decide⟩, ⟨55, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 3, _, h => by omega
  | 4, _, h => ⟨⟨88, by decide⟩, ⟨125, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 5, _, h => ⟨⟨88, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 6, _, h => by omega
  | 7, _, h => ⟨⟨88, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 8, _, h => ⟨⟨88, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 9, _, h => by omega
  | 10, _, h => ⟨⟨88, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 11, _, h => ⟨⟨88, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 12, _, h => by omega
  | 13, _, h => ⟨⟨88, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 14, _, h => ⟨⟨89, by decide⟩, ⟨90, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 15, _, h => by omega
  | 16, _, h => ⟨⟨89, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 17, _, h => ⟨⟨89, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 18, _, h => by omega
  | 19, _, h => ⟨⟨89, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 20, _, h => ⟨⟨89, by decide⟩, ⟨102, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 21, _, h => by omega
  | 22, _, h => ⟨⟨89, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 23, _, h => ⟨⟨89, by decide⟩, ⟨54, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 24, _, h => by omega
  | 25, _, h => ⟨⟨89, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 26, _, h => ⟨⟨90, by decide⟩, ⟨137, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 27, _, h => by omega
  | 28, _, h => ⟨⟨90, by decide⟩, ⟨108, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 29, _, h => ⟨⟨90, by decide⟩, ⟨108, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 30, _, h => by omega
  | 31, _, h => ⟨⟨91, by decide⟩, ⟨95, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 32, _, h => ⟨⟨90, by decide⟩, ⟨102, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 33, _, h => by omega
  | 34, _, h => ⟨⟨91, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 35, _, h => ⟨⟨91, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 36, _, h => by omega
  | 37, _, h => ⟨⟨91, by decide⟩, ⟨48, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 38, _, h => ⟨⟨91, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 39, _, h => by omega
  | 40, _, h => ⟨⟨92, by decide⟩, ⟨94, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 41, _, h => ⟨⟨92, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 42, _, h => by omega
  | 43, _, h => ⟨⟨92, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 44, _, h => ⟨⟨92, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 45, _, h => by omega
  | 46, _, h => ⟨⟨92, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 47, _, h => ⟨⟨92, by decide⟩, ⟨49, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 48, _, h => by omega
  | 49, _, h => ⟨⟨93, by decide⟩, ⟨93, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 50, _, h => ⟨⟨93, by decide⟩, ⟨52, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 51, _, h => by omega
  | 52, _, h => ⟨⟨93, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 53, _, h => ⟨⟨93, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 54, _, h => by omega
  | 55, _, h => ⟨⟨93, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 56, _, h => ⟨⟨93, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 57, _, h => by omega
  | 58, _, h => ⟨⟨93, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 59, _, h => ⟨⟨93, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 60, _, h => by omega
  | 61, _, h => ⟨⟨94, by decide⟩, ⟨92, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 62, _, h => ⟨⟨94, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 63, _, h => by omega
  | 64, _, h => ⟨⟨94, by decide⟩, ⟨52, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 65, _, h => ⟨⟨94, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 66, _, h => by omega
  | 67, _, h => ⟨⟨95, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 68, _, h => ⟨⟨95, by decide⟩, ⟨140, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 69, _, h => by omega
  | 70, _, h => ⟨⟨95, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 71, _, h => ⟨⟨95, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 72, _, h => by omega
  | 73, _, h => ⟨⟨95, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 74, _, h => ⟨⟨95, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 75, _, h => by omega
  | 76, _, h => ⟨⟨96, by decide⟩, ⟨130, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 77, _, h => ⟨⟨96, by decide⟩, ⟨68, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 78, _, h => by omega
  | 79, _, h => ⟨⟨96, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 80, _, h => ⟨⟨96, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 81, _, h => by omega
  | 82, _, h => ⟨⟨96, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 83, _, h => ⟨⟨96, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 84, _, h => by omega
  | 85, _, h => ⟨⟨96, by decide⟩, ⟨62, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 86, _, h => ⟨⟨97, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 87, _, h => by omega
  | 88, _, h => ⟨⟨97, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 89, _, h => ⟨⟨97, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 90, _, h => by omega
  | 91, _, h => ⟨⟨97, by decide⟩, ⟨45, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 92, _, h => ⟨⟨97, by decide⟩, ⟨76, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 93, _, h => by omega
  | 94, _, h => ⟨⟨97, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 95, _, h => ⟨⟨98, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 96, _, h => by omega
  | 97, _, h => ⟨⟨98, by decide⟩, ⟨55, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 98, _, h => ⟨⟨98, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 99, _, h => by omega
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g901 : (r : ℕ) → r < 100 → (901+r)%3≠0 → Row (901+r)
  | 0, _, h => ⟨⟨98, by decide⟩, ⟨50, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 1, _, h => ⟨⟨98, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 2, _, h => by omega
  | 3, _, h => ⟨⟨99, by decide⟩, ⟨77, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 4, _, h => ⟨⟨99, by decide⟩, ⟨77, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 5, _, h => by omega
  | 6, _, h => ⟨⟨99, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 7, _, h => ⟨⟨99, by decide⟩, ⟨45, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 8, _, h => by omega
  | 9, _, h => ⟨⟨99, by decide⟩, ⟨45, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 10, _, h => ⟨⟨99, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 11, _, h => by omega
  | 12, _, h => ⟨⟨99, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 13, _, h => ⟨⟨100, by decide⟩, ⟨60, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 14, _, h => by omega
  | 15, _, h => ⟨⟨100, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 16, _, h => ⟨⟨100, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 17, _, h => by omega
  | 18, _, h => ⟨⟨100, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 19, _, h => ⟨⟨100, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 20, _, h => by omega
  | 21, _, h => ⟨⟨101, by decide⟩, ⟨77, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 22, _, h => ⟨⟨101, by decide⟩, ⟨77, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 23, _, h => by omega
  | 24, _, h => ⟨⟨101, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 25, _, h => ⟨⟨101, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 26, _, h => by omega
  | 27, _, h => ⟨⟨101, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 28, _, h => ⟨⟨101, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 29, _, h => by omega
  | 30, _, h => ⟨⟨102, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 31, _, h => ⟨⟨102, by decide⟩, ⟨111, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 32, _, h => by omega
  | 33, _, h => ⟨⟨102, by decide⟩, ⟨25, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 34, _, h => ⟨⟨102, by decide⟩, ⟨24, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 35, _, h => by omega
  | 36, _, h => ⟨⟨102, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 37, _, h => ⟨⟨102, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 38, _, h => by omega
  | 39, _, h => ⟨⟨103, by decide⟩, ⟨118, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 40, _, h => ⟨⟨103, by decide⟩, ⟨121, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 41, _, h => by omega
  | 42, _, h => ⟨⟨103, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 43, _, h => ⟨⟨103, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 44, _, h => by omega
  | 45, _, h => ⟨⟨103, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 46, _, h => ⟨⟨103, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 47, _, h => by omega
  | 48, _, h => ⟨⟨103, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 49, _, h => ⟨⟨104, by decide⟩, ⟨106, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 50, _, h => by omega
  | 51, _, h => ⟨⟨104, by decide⟩, ⟨64, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 52, _, h => ⟨⟨104, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 53, _, h => by omega
  | 54, _, h => ⟨⟨104, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 55, _, h => ⟨⟨104, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 56, _, h => by omega
  | 57, _, h => ⟨⟨104, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 58, _, h => ⟨⟨105, by decide⟩, ⟨117, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 59, _, h => by omega
  | 60, _, h => ⟨⟨105, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 61, _, h => ⟨⟨105, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 62, _, h => by omega
  | 63, _, h => ⟨⟨105, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 64, _, h => ⟨⟨105, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 65, _, h => by omega
  | 66, _, h => ⟨⟨105, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 67, _, h => ⟨⟨106, by decide⟩, ⟨84, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 68, _, h => by omega
  | 69, _, h => ⟨⟨106, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 70, _, h => ⟨⟨106, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 71, _, h => by omega
  | 72, _, h => ⟨⟨106, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 73, _, h => ⟨⟨106, by decide⟩, ⟨24, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 74, _, h => by omega
  | 75, _, h => ⟨⟨106, by decide⟩, ⟨45, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 76, _, h => ⟨⟨106, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 77, _, h => by omega
  | 78, _, h => ⟨⟨107, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 79, _, h => ⟨⟨107, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 80, _, h => by omega
  | 81, _, h => ⟨⟨107, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 82, _, h => ⟨⟨107, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 83, _, h => by omega
  | 84, _, h => ⟨⟨107, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 85, _, h => ⟨⟨107, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 86, _, h => by omega
  | 87, _, h => ⟨⟨108, by decide⟩, ⟨112, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 88, _, h => ⟨⟨108, by decide⟩, ⟨131, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 89, _, h => by omega
  | 90, _, h => ⟨⟨108, by decide⟩, ⟨198, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 91, _, h => ⟨⟨108, by decide⟩, ⟨89, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 92, _, h => by omega
  | 93, _, h => ⟨⟨108, by decide⟩, ⟨112, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 94, _, h => ⟨⟨109, by decide⟩, ⟨48, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 95, _, h => by omega
  | 96, _, h => ⟨⟨109, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 97, _, h => ⟨⟨109, by decide⟩, ⟨78, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 98, _, h => by omega
  | 99, _, h => ⟨⟨109, by decide⟩, ⟨90, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g1001 : (r : ℕ) → r < 100 → (1001+r)%3≠0 → Row (1001+r)
  | 0, _, h => ⟨⟨109, by decide⟩, ⟨58, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 1, _, h => by omega
  | 2, _, h => ⟨⟨110, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 3, _, h => ⟨⟨110, by decide⟩, ⟨49, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 4, _, h => by omega
  | 5, _, h => ⟨⟨110, by decide⟩, ⟨25, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 6, _, h => ⟨⟨110, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 7, _, h => by omega
  | 8, _, h => ⟨⟨110, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 9, _, h => ⟨⟨110, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 10, _, h => by omega
  | 11, _, h => ⟨⟨111, by decide⟩, ⟨166, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 12, _, h => ⟨⟨111, by decide⟩, ⟨137, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 13, _, h => by omega
  | 14, _, h => ⟨⟨111, by decide⟩, ⟨52, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 15, _, h => ⟨⟨111, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 16, _, h => by omega
  | 17, _, h => ⟨⟨111, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 18, _, h => ⟨⟨111, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 19, _, h => by omega
  | 20, _, h => ⟨⟨112, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 21, _, h => ⟨⟨112, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 22, _, h => by omega
  | 23, _, h => ⟨⟨112, by decide⟩, ⟨48, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 24, _, h => ⟨⟨112, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 25, _, h => by omega
  | 26, _, h => ⟨⟨112, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 27, _, h => ⟨⟨112, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 28, _, h => by omega
  | 29, _, h => ⟨⟨113, by decide⟩, ⟨118, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 30, _, h => ⟨⟨113, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 31, _, h => by omega
  | 32, _, h => ⟨⟨113, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 33, _, h => ⟨⟨113, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 34, _, h => by omega
  | 35, _, h => ⟨⟨113, by decide⟩, ⟨25, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 36, _, h => ⟨⟨113, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 37, _, h => by omega
  | 38, _, h => ⟨⟨114, by decide⟩, ⟨173, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 39, _, h => ⟨⟨114, by decide⟩, ⟨96, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 40, _, h => by omega
  | 41, _, h => ⟨⟨114, by decide⟩, ⟨105, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 42, _, h => ⟨⟨114, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 43, _, h => by omega
  | 44, _, h => ⟨⟨114, by decide⟩, ⟨81, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 45, _, h => ⟨⟨114, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 46, _, h => by omega
  | 47, _, h => ⟨⟨115, by decide⟩, ⟨105, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 48, _, h => ⟨⟨115, by decide⟩, ⟨104, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 49, _, h => by omega
  | 50, _, h => ⟨⟨115, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 51, _, h => ⟨⟨115, by decide⟩, ⟨58, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 52, _, h => by omega
  | 53, _, h => ⟨⟨115, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 54, _, h => ⟨⟨115, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 55, _, h => by omega
  | 56, _, h => ⟨⟨116, by decide⟩, ⟨117, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 57, _, h => ⟨⟨115, by decide⟩, ⟨58, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 58, _, h => by omega
  | 59, _, h => ⟨⟨116, by decide⟩, ⟨77, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 60, _, h => ⟨⟨116, by decide⟩, ⟨48, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 61, _, h => by omega
  | 62, _, h => ⟨⟨116, by decide⟩, ⟨25, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 63, _, h => ⟨⟨116, by decide⟩, ⟨22, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 64, _, h => by omega
  | 65, _, h => ⟨⟨117, by decide⟩, ⟨96, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 66, _, h => ⟨⟨117, by decide⟩, ⟨65, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 67, _, h => by omega
  | 68, _, h => ⟨⟨117, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 69, _, h => ⟨⟨117, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 70, _, h => by omega
  | 71, _, h => ⟨⟨117, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 72, _, h => ⟨⟨117, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 73, _, h => by omega
  | 74, _, h => ⟨⟨117, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 75, _, h => ⟨⟨118, by decide⟩, ⟨95, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 76, _, h => by omega
  | 77, _, h => ⟨⟨118, by decide⟩, ⟨68, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 78, _, h => ⟨⟨118, by decide⟩, ⟨45, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 79, _, h => by omega
  | 80, _, h => ⟨⟨118, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 81, _, h => ⟨⟨118, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 82, _, h => by omega
  | 83, _, h => ⟨⟨118, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 84, _, h => ⟨⟨119, by decide⟩, ⟨75, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 85, _, h => by omega
  | 86, _, h => ⟨⟨119, by decide⟩, ⟨120, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 87, _, h => ⟨⟨119, by decide⟩, ⟨83, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 88, _, h => by omega
  | 89, _, h => ⟨⟨119, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 90, _, h => ⟨⟨119, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 91, _, h => by omega
  | 92, _, h => ⟨⟨119, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 93, _, h => ⟨⟨120, by decide⟩, ⟨57, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 94, _, h => by omega
  | 95, _, h => ⟨⟨120, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 96, _, h => ⟨⟨120, by decide⟩, ⟨65, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 97, _, h => by omega
  | 98, _, h => ⟨⟨120, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 99, _, h => ⟨⟨120, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g1101 : (r : ℕ) → r < 100 → (1101+r)%3≠0 → Row (1101+r)
  | 0, _, h => by omega
  | 1, _, h => ⟨⟨120, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 2, _, h => ⟨⟨120, by decide⟩, ⟨59, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 3, _, h => by omega
  | 4, _, h => ⟨⟨121, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 5, _, h => ⟨⟨121, by decide⟩, ⟨74, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 6, _, h => by omega
  | 7, _, h => ⟨⟨121, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 8, _, h => ⟨⟨121, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 9, _, h => by omega
  | 10, _, h => ⟨⟨122, by decide⟩, ⟨116, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 11, _, h => ⟨⟨122, by decide⟩, ⟨94, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 12, _, h => by omega
  | 13, _, h => ⟨⟨122, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 14, _, h => ⟨⟨122, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 15, _, h => by omega
  | 16, _, h => ⟨⟨122, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 17, _, h => ⟨⟨122, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 18, _, h => by omega
  | 19, _, h => ⟨⟨123, by decide⟩, ⟨100, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 20, _, h => ⟨⟨123, by decide⟩, ⟨101, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 21, _, h => by omega
  | 22, _, h => ⟨⟨123, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 23, _, h => ⟨⟨123, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 24, _, h => by omega
  | 25, _, h => ⟨⟨123, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 26, _, h => ⟨⟨123, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 27, _, h => by omega
  | 28, _, h => ⟨⟨123, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 29, _, h => ⟨⟨124, by decide⟩, ⟨108, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 30, _, h => by omega
  | 31, _, h => ⟨⟨124, by decide⟩, ⟨62, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 32, _, h => ⟨⟨124, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 33, _, h => by omega
  | 34, _, h => ⟨⟨124, by decide⟩, ⟨55, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 35, _, h => ⟨⟨124, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 36, _, h => by omega
  | 37, _, h => ⟨⟨125, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 38, _, h => ⟨⟨125, by decide⟩, ⟨97, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 39, _, h => by omega
  | 40, _, h => ⟨⟨125, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 41, _, h => ⟨⟨125, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 42, _, h => by omega
  | 43, _, h => ⟨⟨125, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 44, _, h => ⟨⟨125, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 45, _, h => by omega
  | 46, _, h => ⟨⟨125, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 47, _, h => ⟨⟨125, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 48, _, h => by omega
  | 49, _, h => ⟨⟨126, by decide⟩, ⟨63, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 50, _, h => ⟨⟨126, by decide⟩, ⟨63, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 51, _, h => by omega
  | 52, _, h => ⟨⟨126, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 53, _, h => ⟨⟨126, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 54, _, h => by omega
  | 55, _, h => ⟨⟨126, by decide⟩, ⟨69, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 56, _, h => ⟨⟨126, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 57, _, h => by omega
  | 58, _, h => ⟨⟨127, by decide⟩, ⟨95, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 59, _, h => ⟨⟨127, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 60, _, h => by omega
  | 61, _, h => ⟨⟨127, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 62, _, h => ⟨⟨127, by decide⟩, ⟨59, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 63, _, h => by omega
  | 64, _, h => ⟨⟨127, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 65, _, h => ⟨⟨128, by decide⟩, ⟨92, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 66, _, h => by omega
  | 67, _, h => ⟨⟨128, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 68, _, h => ⟨⟨128, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 69, _, h => by omega
  | 70, _, h => ⟨⟨128, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 71, _, h => ⟨⟨128, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 72, _, h => by omega
  | 73, _, h => ⟨⟨128, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 74, _, h => ⟨⟨129, by decide⟩, ⟨94, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 75, _, h => by omega
  | 76, _, h => ⟨⟨129, by decide⟩, ⟨71, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 77, _, h => ⟨⟨129, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 78, _, h => by omega
  | 79, _, h => ⟨⟨129, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 80, _, h => ⟨⟨129, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 81, _, h => by omega
  | 82, _, h => ⟨⟨129, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 83, _, h => ⟨⟨130, by decide⟩, ⟨111, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 84, _, h => by omega
  | 85, _, h => ⟨⟨130, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 86, _, h => ⟨⟨130, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 87, _, h => by omega
  | 88, _, h => ⟨⟨130, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 89, _, h => ⟨⟨130, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 90, _, h => by omega
  | 91, _, h => ⟨⟨130, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 92, _, h => ⟨⟨130, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 93, _, h => by omega
  | 94, _, h => ⟨⟨131, by decide⟩, ⟨203, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 95, _, h => ⟨⟨131, by decide⟩, ⟨63, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 96, _, h => by omega
  | 97, _, h => ⟨⟨131, by decide⟩, ⟨55, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 98, _, h => ⟨⟨131, by decide⟩, ⟨49, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 99, _, h => by omega
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g1201 : (r : ℕ) → r < 100 → (1201+r)%3≠0 → Row (1201+r)
  | 0, _, h => ⟨⟨132, by decide⟩, ⟨76, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 1, _, h => ⟨⟨132, by decide⟩, ⟨84, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 2, _, h => by omega
  | 3, _, h => ⟨⟨132, by decide⟩, ⟨58, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 4, _, h => ⟨⟨132, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 5, _, h => by omega
  | 6, _, h => ⟨⟨132, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 7, _, h => ⟨⟨132, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 8, _, h => by omega
  | 9, _, h => ⟨⟨132, by decide⟩, ⟨50, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 10, _, h => ⟨⟨132, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 11, _, h => by omega
  | 12, _, h => ⟨⟨133, by decide⟩, ⟨95, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 13, _, h => ⟨⟨133, by decide⟩, ⟨45, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 14, _, h => by omega
  | 15, _, h => ⟨⟨133, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 16, _, h => ⟨⟨133, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 17, _, h => by omega
  | 18, _, h => ⟨⟨134, by decide⟩, ⟨117, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 19, _, h => ⟨⟨134, by decide⟩, ⟨104, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 20, _, h => by omega
  | 21, _, h => ⟨⟨134, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 22, _, h => ⟨⟨134, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 23, _, h => by omega
  | 24, _, h => ⟨⟨134, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 25, _, h => ⟨⟨134, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 26, _, h => by omega
  | 27, _, h => ⟨⟨134, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 28, _, h => ⟨⟨135, by decide⟩, ⟨92, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 29, _, h => by omega
  | 30, _, h => ⟨⟨135, by decide⟩, ⟨91, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 31, _, h => ⟨⟨135, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 32, _, h => by omega
  | 33, _, h => ⟨⟨135, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 34, _, h => ⟨⟨135, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 35, _, h => by omega
  | 36, _, h => ⟨⟨135, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 37, _, h => ⟨⟨135, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 38, _, h => by omega
  | 39, _, h => ⟨⟨136, by decide⟩, ⟨91, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 40, _, h => ⟨⟨136, by decide⟩, ⟨83, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 41, _, h => by omega
  | 42, _, h => ⟨⟨136, by decide⟩, ⟨22, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 43, _, h => ⟨⟨136, by decide⟩, ⟨21, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 44, _, h => by omega
  | 45, _, h => ⟨⟨136, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 46, _, h => ⟨⟨137, by decide⟩, ⟨48, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 47, _, h => by omega
  | 48, _, h => ⟨⟨137, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 49, _, h => ⟨⟨137, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 50, _, h => by omega
  | 51, _, h => ⟨⟨137, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 52, _, h => ⟨⟨137, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 53, _, h => by omega
  | 54, _, h => ⟨⟨137, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 55, _, h => ⟨⟨138, by decide⟩, ⟨100, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 56, _, h => by omega
  | 57, _, h => ⟨⟨138, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 58, _, h => ⟨⟨138, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 59, _, h => by omega
  | 60, _, h => ⟨⟨138, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 61, _, h => ⟨⟨138, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 62, _, h => by omega
  | 63, _, h => ⟨⟨138, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 64, _, h => ⟨⟨139, by decide⟩, ⟨82, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 65, _, h => by omega
  | 66, _, h => ⟨⟨139, by decide⟩, ⟨110, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 67, _, h => ⟨⟨139, by decide⟩, ⟨63, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 68, _, h => by omega
  | 69, _, h => ⟨⟨139, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 70, _, h => ⟨⟨139, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 71, _, h => by omega
  | 72, _, h => ⟨⟨139, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 73, _, h => ⟨⟨140, by decide⟩, ⟨102, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 74, _, h => by omega
  | 75, _, h => ⟨⟨140, by decide⟩, ⟨21, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 76, _, h => ⟨⟨140, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 77, _, h => by omega
  | 78, _, h => ⟨⟨140, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 79, _, h => ⟨⟨140, by decide⟩, ⟨21, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 80, _, h => by omega
  | 81, _, h => ⟨⟨140, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 82, _, h => ⟨⟨140, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 83, _, h => by omega
  | 84, _, h => ⟨⟨141, by decide⟩, ⟨27, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 85, _, h => ⟨⟨141, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 86, _, h => by omega
  | 87, _, h => ⟨⟨141, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 88, _, h => ⟨⟨141, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 89, _, h => by omega
  | 90, _, h => ⟨⟨141, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 91, _, h => ⟨⟨141, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 92, _, h => by omega
  | 93, _, h => ⟨⟨142, by decide⟩, ⟨64, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 94, _, h => ⟨⟨142, by decide⟩, ⟨64, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 95, _, h => by omega
  | 96, _, h => ⟨⟨142, by decide⟩, ⟨56, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 97, _, h => ⟨⟨142, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 98, _, h => by omega
  | 99, _, h => ⟨⟨143, by decide⟩, ⟨86, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g1301 : (r : ℕ) → r < 100 → (1301+r)%3≠0 → Row (1301+r)
  | 0, _, h => ⟨⟨143, by decide⟩, ⟨100, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 1, _, h => by omega
  | 2, _, h => ⟨⟨143, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 3, _, h => ⟨⟨143, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 4, _, h => by omega
  | 5, _, h => ⟨⟨143, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 6, _, h => ⟨⟨143, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 7, _, h => by omega
  | 8, _, h => ⟨⟨143, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 9, _, h => ⟨⟨143, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 10, _, h => by omega
  | 11, _, h => ⟨⟨144, by decide⟩, ⟨79, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 12, _, h => ⟨⟨144, by decide⟩, ⟨49, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 13, _, h => by omega
  | 14, _, h => ⟨⟨144, by decide⟩, ⟨63, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 15, _, h => ⟨⟨144, by decide⟩, ⟨97, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 16, _, h => by omega
  | 17, _, h => ⟨⟨144, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 18, _, h => ⟨⟨144, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 19, _, h => by omega
  | 20, _, h => ⟨⟨145, by decide⟩, ⟨87, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 21, _, h => ⟨⟨145, by decide⟩, ⟨93, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 22, _, h => by omega
  | 23, _, h => ⟨⟨145, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 24, _, h => ⟨⟨145, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 25, _, h => by omega
  | 26, _, h => ⟨⟨145, by decide⟩, ⟨55, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 27, _, h => ⟨⟨145, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 28, _, h => by omega
  | 29, _, h => ⟨⟨146, by decide⟩, ⟨144, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 30, _, h => ⟨⟨146, by decide⟩, ⟨96, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 31, _, h => by omega
  | 32, _, h => ⟨⟨146, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 33, _, h => ⟨⟨146, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 34, _, h => by omega
  | 35, _, h => ⟨⟨147, by decide⟩, ⟨158, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 36, _, h => ⟨⟨147, by decide⟩, ⟨78, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 37, _, h => by omega
  | 38, _, h => ⟨⟨147, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 39, _, h => ⟨⟨147, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 40, _, h => by omega
  | 41, _, h => ⟨⟨147, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 42, _, h => ⟨⟨147, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 43, _, h => by omega
  | 44, _, h => ⟨⟨147, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 45, _, h => ⟨⟨148, by decide⟩, ⟨89, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 46, _, h => by omega
  | 47, _, h => ⟨⟨148, by decide⟩, ⟨77, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 48, _, h => ⟨⟨148, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 49, _, h => by omega
  | 50, _, h => ⟨⟨148, by decide⟩, ⟨61, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 51, _, h => ⟨⟨148, by decide⟩, ⟨79, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 52, _, h => by omega
  | 53, _, h => ⟨⟨148, by decide⟩, ⟨48, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 54, _, h => ⟨⟨149, by decide⟩, ⟨146, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 55, _, h => by omega
  | 56, _, h => ⟨⟨149, by decide⟩, ⟨45, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 57, _, h => ⟨⟨149, by decide⟩, ⟨75, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 58, _, h => by omega
  | 59, _, h => ⟨⟨149, by decide⟩, ⟨54, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 60, _, h => ⟨⟨149, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 61, _, h => by omega
  | 62, _, h => ⟨⟨149, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 63, _, h => ⟨⟨150, by decide⟩, ⟨83, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 64, _, h => by omega
  | 65, _, h => ⟨⟨150, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 66, _, h => ⟨⟨150, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 67, _, h => by omega
  | 68, _, h => ⟨⟨150, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 69, _, h => ⟨⟨150, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 70, _, h => by omega
  | 71, _, h => ⟨⟨150, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 72, _, h => ⟨⟨150, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 73, _, h => by omega
  | 74, _, h => ⟨⟨151, by decide⟩, ⟨73, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 75, _, h => ⟨⟨151, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 76, _, h => by omega
  | 77, _, h => ⟨⟨151, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 78, _, h => ⟨⟨151, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 79, _, h => by omega
  | 80, _, h => ⟨⟨151, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 81, _, h => ⟨⟨152, by decide⟩, ⟨97, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 82, _, h => by omega
  | 83, _, h => ⟨⟨152, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 84, _, h => ⟨⟨152, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 85, _, h => by omega
  | 86, _, h => ⟨⟨152, by decide⟩, ⟨45, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 87, _, h => ⟨⟨152, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 88, _, h => by omega
  | 89, _, h => ⟨⟨152, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 90, _, h => ⟨⟨152, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 91, _, h => by omega
  | 92, _, h => ⟨⟨152, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 93, _, h => ⟨⟨153, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 94, _, h => by omega
  | 95, _, h => ⟨⟨153, by decide⟩, ⟨55, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 96, _, h => ⟨⟨153, by decide⟩, ⟨55, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 97, _, h => by omega
  | 98, _, h => ⟨⟨153, by decide⟩, ⟨63, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 99, _, h => ⟨⟨154, by decide⟩, ⟨79, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g1401 : (r : ℕ) → r < 100 → (1401+r)%3≠0 → Row (1401+r)
  | 0, _, h => by omega
  | 1, _, h => ⟨⟨154, by decide⟩, ⟨49, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 2, _, h => ⟨⟨154, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 3, _, h => by omega
  | 4, _, h => ⟨⟨154, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 5, _, h => ⟨⟨154, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 6, _, h => by omega
  | 7, _, h => ⟨⟨155, by decide⟩, ⟨120, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 8, _, h => ⟨⟨155, by decide⟩, ⟨149, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 9, _, h => by omega
  | 10, _, h => ⟨⟨155, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 11, _, h => ⟨⟨155, by decide⟩, ⟨113, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 12, _, h => by omega
  | 13, _, h => ⟨⟨155, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 14, _, h => ⟨⟨155, by decide⟩, ⟨50, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 15, _, h => by omega
  | 16, _, h => ⟨⟨155, by decide⟩, ⟨45, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 17, _, h => ⟨⟨155, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 18, _, h => by omega
  | 19, _, h => ⟨⟨156, by decide⟩, ⟨71, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 20, _, h => ⟨⟨156, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 21, _, h => by omega
  | 22, _, h => ⟨⟨156, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 23, _, h => ⟨⟨156, by decide⟩, ⟨26, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 24, _, h => by omega
  | 25, _, h => ⟨⟨156, by decide⟩, ⟨58, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 26, _, h => ⟨⟨156, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 27, _, h => by omega
  | 28, _, h => ⟨⟨157, by decide⟩, ⟨74, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 29, _, h => ⟨⟨157, by decide⟩, ⟨59, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 30, _, h => by omega
  | 31, _, h => ⟨⟨157, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 32, _, h => ⟨⟨157, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 33, _, h => by omega
  | 34, _, h => ⟨⟨157, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 35, _, h => ⟨⟨158, by decide⟩, ⟨74, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 36, _, h => by omega
  | 37, _, h => ⟨⟨158, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 38, _, h => ⟨⟨158, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 39, _, h => by omega
  | 40, _, h => ⟨⟨158, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 41, _, h => ⟨⟨158, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 42, _, h => by omega
  | 43, _, h => ⟨⟨158, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 44, _, h => ⟨⟨159, by decide⟩, ⟨105, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 45, _, h => by omega
  | 46, _, h => ⟨⟨159, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 47, _, h => ⟨⟨159, by decide⟩, ⟨80, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 48, _, h => by omega
  | 49, _, h => ⟨⟨159, by decide⟩, ⟨63, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 50, _, h => ⟨⟨159, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 51, _, h => by omega
  | 52, _, h => ⟨⟨159, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 53, _, h => ⟨⟨160, by decide⟩, ⟨103, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 54, _, h => by omega
  | 55, _, h => ⟨⟨160, by decide⟩, ⟨49, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 56, _, h => ⟨⟨160, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 57, _, h => by omega
  | 58, _, h => ⟨⟨160, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 59, _, h => ⟨⟨160, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 60, _, h => by omega
  | 61, _, h => ⟨⟨160, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 62, _, h => ⟨⟨160, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 63, _, h => by omega
  | 64, _, h => ⟨⟨161, by decide⟩, ⟨91, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 65, _, h => ⟨⟨161, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 66, _, h => by omega
  | 67, _, h => ⟨⟨161, by decide⟩, ⟨70, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 68, _, h => ⟨⟨161, by decide⟩, ⟨45, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 69, _, h => by omega
  | 70, _, h => ⟨⟨161, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 71, _, h => ⟨⟨162, by decide⟩, ⟨54, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 72, _, h => by omega
  | 73, _, h => ⟨⟨162, by decide⟩, ⟨49, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 74, _, h => ⟨⟨162, by decide⟩, ⟨54, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 75, _, h => by omega
  | 76, _, h => ⟨⟨162, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 77, _, h => ⟨⟨162, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 78, _, h => by omega
  | 79, _, h => ⟨⟨162, by decide⟩, ⟨50, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 80, _, h => ⟨⟨162, by decide⟩, ⟨62, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 81, _, h => by omega
  | 82, _, h => ⟨⟨162, by decide⟩, ⟨64, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 83, _, h => ⟨⟨163, by decide⟩, ⟨84, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 84, _, h => by omega
  | 85, _, h => ⟨⟨163, by decide⟩, ⟨70, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 86, _, h => ⟨⟨163, by decide⟩, ⟨69, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 87, _, h => by omega
  | 88, _, h => ⟨⟨163, by decide⟩, ⟨62, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 89, _, h => ⟨⟨163, by decide⟩, ⟨63, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 90, _, h => by omega
  | 91, _, h => ⟨⟨163, by decide⟩, ⟨69, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 92, _, h => ⟨⟨164, by decide⟩, ⟨228, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 93, _, h => by omega
  | 94, _, h => ⟨⟨164, by decide⟩, ⟨126, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 95, _, h => ⟨⟨163, by decide⟩, ⟨82, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 96, _, h => by omega
  | 97, _, h => ⟨⟨165, by decide⟩, ⟨90, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 98, _, h => ⟨⟨165, by decide⟩, ⟨90, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 99, _, h => by omega
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g1501 : (r : ℕ) → r < 100 → (1501+r)%3≠0 → Row (1501+r)
  | 0, _, h => ⟨⟨165, by decide⟩, ⟨48, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 1, _, h => ⟨⟨165, by decide⟩, ⟨54, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 2, _, h => by omega
  | 3, _, h => ⟨⟨165, by decide⟩, ⟨52, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 4, _, h => ⟨⟨165, by decide⟩, ⟨45, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 5, _, h => by omega
  | 6, _, h => ⟨⟨165, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 7, _, h => ⟨⟨166, by decide⟩, ⟨134, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 8, _, h => by omega
  | 9, _, h => ⟨⟨166, by decide⟩, ⟨172, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 10, _, h => ⟨⟨166, by decide⟩, ⟨126, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 11, _, h => by omega
  | 12, _, h => ⟨⟨166, by decide⟩, ⟨62, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 13, _, h => ⟨⟨166, by decide⟩, ⟨62, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 14, _, h => by omega
  | 15, _, h => ⟨⟨166, by decide⟩, ⟨92, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 16, _, h => ⟨⟨167, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 17, _, h => by omega
  | 18, _, h => ⟨⟨167, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 19, _, h => ⟨⟨167, by decide⟩, ⟨49, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 20, _, h => by omega
  | 21, _, h => ⟨⟨167, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 22, _, h => ⟨⟨167, by decide⟩, ⟨55, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 23, _, h => by omega
  | 24, _, h => ⟨⟨167, by decide⟩, ⟨50, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 25, _, h => ⟨⟨167, by decide⟩, ⟨45, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 26, _, h => by omega
  | 27, _, h => ⟨⟨168, by decide⟩, ⟨67, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 28, _, h => ⟨⟨168, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 29, _, h => by omega
  | 30, _, h => ⟨⟨168, by decide⟩, ⟨54, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 31, _, h => ⟨⟨168, by decide⟩, ⟨87, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 32, _, h => by omega
  | 33, _, h => ⟨⟨168, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 34, _, h => ⟨⟨169, by decide⟩, ⟨113, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 35, _, h => by omega
  | 36, _, h => ⟨⟨169, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 37, _, h => ⟨⟨169, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 38, _, h => by omega
  | 39, _, h => ⟨⟨169, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 40, _, h => ⟨⟨169, by decide⟩, ⟨25, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 41, _, h => by omega
  | 42, _, h => ⟨⟨169, by decide⟩, ⟨31, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 43, _, h => ⟨⟨169, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 44, _, h => by omega
  | 45, _, h => ⟨⟨170, by decide⟩, ⟨79, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 46, _, h => ⟨⟨170, by decide⟩, ⟨67, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 47, _, h => by omega
  | 48, _, h => ⟨⟨170, by decide⟩, ⟨56, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 49, _, h => ⟨⟨170, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 50, _, h => by omega
  | 51, _, h => ⟨⟨170, by decide⟩, ⟨56, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 52, _, h => ⟨⟨170, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 53, _, h => by omega
  | 54, _, h => ⟨⟨171, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 55, _, h => ⟨⟨171, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 56, _, h => by omega
  | 57, _, h => ⟨⟨171, by decide⟩, ⟨67, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 58, _, h => ⟨⟨171, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 59, _, h => by omega
  | 60, _, h => ⟨⟨171, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 61, _, h => ⟨⟨171, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 62, _, h => by omega
  | 63, _, h => ⟨⟨172, by decide⟩, ⟨78, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 64, _, h => ⟨⟨172, by decide⟩, ⟨79, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 65, _, h => by omega
  | 66, _, h => ⟨⟨172, by decide⟩, ⟨67, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 67, _, h => ⟨⟨172, by decide⟩, ⟨67, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 68, _, h => by omega
  | 69, _, h => ⟨⟨172, by decide⟩, ⟨49, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 70, _, h => ⟨⟨172, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 71, _, h => by omega
  | 72, _, h => ⟨⟨173, by decide⟩, ⟨71, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 73, _, h => ⟨⟨173, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 74, _, h => by omega
  | 75, _, h => ⟨⟨173, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 76, _, h => ⟨⟨173, by decide⟩, ⟨67, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 77, _, h => by omega
  | 78, _, h => ⟨⟨173, by decide⟩, ⟨73, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 79, _, h => ⟨⟨173, by decide⟩, ⟨73, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 80, _, h => by omega
  | 81, _, h => ⟨⟨173, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 82, _, h => ⟨⟨174, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 83, _, h => by omega
  | 84, _, h => ⟨⟨174, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 85, _, h => ⟨⟨174, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 86, _, h => by omega
  | 87, _, h => ⟨⟨174, by decide⟩, ⟨48, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 88, _, h => ⟨⟨174, by decide⟩, ⟨54, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 89, _, h => by omega
  | 90, _, h => ⟨⟨174, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 91, _, h => ⟨⟨175, by decide⟩, ⟨101, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 92, _, h => by omega
  | 93, _, h => ⟨⟨175, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 94, _, h => ⟨⟨175, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 95, _, h => by omega
  | 96, _, h => ⟨⟨175, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 97, _, h => ⟨⟨175, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 98, _, h => by omega
  | 99, _, h => ⟨⟨176, by decide⟩, ⟨108, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g1601 : (r : ℕ) → r < 100 → (1601+r)%3≠0 → Row (1601+r)
  | 0, _, h => ⟨⟨176, by decide⟩, ⟨90, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 1, _, h => by omega
  | 2, _, h => ⟨⟨176, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 3, _, h => ⟨⟨176, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 4, _, h => by omega
  | 5, _, h => ⟨⟨176, by decide⟩, ⟨73, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 6, _, h => ⟨⟨177, by decide⟩, ⟨78, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 7, _, h => by omega
  | 8, _, h => ⟨⟨177, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 9, _, h => ⟨⟨177, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 10, _, h => by omega
  | 11, _, h => ⟨⟨177, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 12, _, h => ⟨⟨177, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 13, _, h => by omega
  | 14, _, h => ⟨⟨177, by decide⟩, ⟨79, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 15, _, h => ⟨⟨177, by decide⟩, ⟨67, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 16, _, h => by omega
  | 17, _, h => ⟨⟨178, by decide⟩, ⟨84, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 18, _, h => ⟨⟨178, by decide⟩, ⟨84, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 19, _, h => by omega
  | 20, _, h => ⟨⟨178, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 21, _, h => ⟨⟨178, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 22, _, h => by omega
  | 23, _, h => ⟨⟨178, by decide⟩, ⟨48, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 24, _, h => ⟨⟨178, by decide⟩, ⟨49, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 25, _, h => by omega
  | 26, _, h => ⟨⟨179, by decide⟩, ⟨186, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 27, _, h => ⟨⟨179, by decide⟩, ⟨90, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 28, _, h => by omega
  | 29, _, h => ⟨⟨179, by decide⟩, ⟨150, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 30, _, h => ⟨⟨179, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 31, _, h => by omega
  | 32, _, h => ⟨⟨179, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 33, _, h => ⟨⟨179, by decide⟩, ⟨78, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 34, _, h => by omega
  | 35, _, h => ⟨⟨180, by decide⟩, ⟨102, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 36, _, h => ⟨⟨180, by decide⟩, ⟨150, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 37, _, h => by omega
  | 38, _, h => ⟨⟨180, by decide⟩, ⟨54, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 39, _, h => ⟨⟨180, by decide⟩, ⟨54, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 40, _, h => by omega
  | 41, _, h => ⟨⟨180, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 42, _, h => ⟨⟨180, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 43, _, h => by omega
  | 44, _, h => ⟨⟨181, by decide⟩, ⟨250, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 45, _, h => ⟨⟨180, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 46, _, h => by omega
  | 47, _, h => ⟨⟨181, by decide⟩, ⟨198, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 48, _, h => ⟨⟨181, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 49, _, h => by omega
  | 50, _, h => ⟨⟨181, by decide⟩, ⟨90, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 51, _, h => ⟨⟨181, by decide⟩, ⟨96, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 52, _, h => by omega
  | 53, _, h => ⟨⟨182, by decide⟩, ⟨192, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 54, _, h => ⟨⟨182, by decide⟩, ⟨137, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 55, _, h => by omega
  | 56, _, h => ⟨⟨182, by decide⟩, ⟨186, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 57, _, h => ⟨⟨182, by decide⟩, ⟨126, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 58, _, h => by omega
  | 59, _, h => ⟨⟨182, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 60, _, h => ⟨⟨182, by decide⟩, ⟨68, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 61, _, h => by omega
  | 62, _, h => ⟨⟨182, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 63, _, h => ⟨⟨183, by decide⟩, ⟨185, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 64, _, h => by omega
  | 65, _, h => ⟨⟨183, by decide⟩, ⟨113, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 66, _, h => ⟨⟨183, by decide⟩, ⟨113, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 67, _, h => by omega
  | 68, _, h => ⟨⟨183, by decide⟩, ⟨95, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 69, _, h => ⟨⟨183, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 70, _, h => by omega
  | 71, _, h => ⟨⟨183, by decide⟩, ⟨55, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 72, _, h => ⟨⟨184, by decide⟩, ⟨70, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 73, _, h => by omega
  | 74, _, h => ⟨⟨184, by decide⟩, ⟨65, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 75, _, h => ⟨⟨184, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 76, _, h => by omega
  | 77, _, h => ⟨⟨184, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 78, _, h => ⟨⟨184, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 79, _, h => by omega
  | 80, _, h => ⟨⟨185, by decide⟩, ⟨130, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 81, _, h => ⟨⟨185, by decide⟩, ⟨88, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 82, _, h => by omega
  | 83, _, h => ⟨⟨185, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 84, _, h => ⟨⟨185, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 85, _, h => by omega
  | 86, _, h => ⟨⟨185, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 87, _, h => ⟨⟨185, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 88, _, h => by omega
  | 89, _, h => ⟨⟨185, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 90, _, h => ⟨⟨186, by decide⟩, ⟨106, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 91, _, h => by omega
  | 92, _, h => ⟨⟨186, by decide⟩, ⟨65, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 93, _, h => ⟨⟨186, by decide⟩, ⟨65, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 94, _, h => by omega
  | 95, _, h => ⟨⟨186, by decide⟩, ⟨76, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 96, _, h => ⟨⟨187, by decide⟩, ⟨82, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 97, _, h => by omega
  | 98, _, h => ⟨⟨187, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 99, _, h => ⟨⟨187, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g1701 : (r : ℕ) → r < 100 → (1701+r)%3≠0 → Row (1701+r)
  | 0, _, h => by omega
  | 1, _, h => ⟨⟨187, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 2, _, h => ⟨⟨187, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 3, _, h => by omega
  | 4, _, h => ⟨⟨187, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 5, _, h => ⟨⟨188, by decide⟩, ⟨145, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 6, _, h => by omega
  | 7, _, h => ⟨⟨188, by decide⟩, ⟨70, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 8, _, h => ⟨⟨188, by decide⟩, ⟨64, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 9, _, h => by omega
  | 10, _, h => ⟨⟨188, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 11, _, h => ⟨⟨188, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 12, _, h => by omega
  | 13, _, h => ⟨⟨188, by decide⟩, ⟨49, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 14, _, h => ⟨⟨189, by decide⟩, ⟨87, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 15, _, h => by omega
  | 16, _, h => ⟨⟨189, by decide⟩, ⟨81, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 17, _, h => ⟨⟨189, by decide⟩, ⟨64, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 18, _, h => by omega
  | 19, _, h => ⟨⟨189, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 20, _, h => ⟨⟨189, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 21, _, h => by omega
  | 22, _, h => ⟨⟨189, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 23, _, h => ⟨⟨189, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 24, _, h => by omega
  | 25, _, h => ⟨⟨190, by decide⟩, ⟨65, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 26, _, h => ⟨⟨190, by decide⟩, ⟨64, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 27, _, h => by omega
  | 28, _, h => ⟨⟨190, by decide⟩, ⟨54, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 29, _, h => ⟨⟨190, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 30, _, h => by omega
  | 31, _, h => ⟨⟨190, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 32, _, h => ⟨⟨190, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 33, _, h => by omega
  | 34, _, h => ⟨⟨191, by decide⟩, ⟨65, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 35, _, h => ⟨⟨191, by decide⟩, ⟨69, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 36, _, h => by omega
  | 37, _, h => ⟨⟨191, by decide⟩, ⟨63, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 38, _, h => ⟨⟨191, by decide⟩, ⟨64, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 39, _, h => by omega
  | 40, _, h => ⟨⟨191, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 41, _, h => ⟨⟨191, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 42, _, h => by omega
  | 43, _, h => ⟨⟨192, by decide⟩, ⟨82, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 44, _, h => ⟨⟨192, by decide⟩, ⟨63, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 45, _, h => by omega
  | 46, _, h => ⟨⟨192, by decide⟩, ⟨68, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 47, _, h => ⟨⟨192, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 48, _, h => by omega
  | 49, _, h => ⟨⟨192, by decide⟩, ⟨52, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 50, _, h => ⟨⟨192, by decide⟩, ⟨65, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 51, _, h => by omega
  | 52, _, h => ⟨⟨193, by decide⟩, ⟨62, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 53, _, h => ⟨⟨193, by decide⟩, ⟨52, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 54, _, h => by omega
  | 55, _, h => ⟨⟨193, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 56, _, h => ⟨⟨193, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 57, _, h => by omega
  | 58, _, h => ⟨⟨193, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 59, _, h => ⟨⟨193, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 60, _, h => by omega
  | 61, _, h => ⟨⟨194, by decide⟩, ⟨79, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 62, _, h => ⟨⟨194, by decide⟩, ⟨51, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 63, _, h => by omega
  | 64, _, h => ⟨⟨194, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 65, _, h => ⟨⟨194, by decide⟩, ⟨85, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 66, _, h => by omega
  | 67, _, h => ⟨⟨194, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 68, _, h => ⟨⟨194, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 69, _, h => by omega
  | 70, _, h => ⟨⟨195, by decide⟩, ⟨57, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 71, _, h => ⟨⟨195, by decide⟩, ⟨69, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 72, _, h => by omega
  | 73, _, h => ⟨⟨195, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 74, _, h => ⟨⟨195, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 75, _, h => by omega
  | 76, _, h => ⟨⟨195, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 77, _, h => ⟨⟨195, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 78, _, h => by omega
  | 79, _, h => ⟨⟨196, by decide⟩, ⟨73, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 80, _, h => ⟨⟨196, by decide⟩, ⟨68, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 81, _, h => by omega
  | 82, _, h => ⟨⟨196, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 83, _, h => ⟨⟨196, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 84, _, h => by omega
  | 85, _, h => ⟨⟨196, by decide⟩, ⟨68, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 86, _, h => ⟨⟨196, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 87, _, h => by omega
  | 88, _, h => ⟨⟨197, by decide⟩, ⟨70, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 89, _, h => ⟨⟨197, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 90, _, h => by omega
  | 91, _, h => ⟨⟨197, by decide⟩, ⟨65, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 92, _, h => ⟨⟨197, by decide⟩, ⟨65, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 93, _, h => by omega
  | 94, _, h => ⟨⟨197, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 95, _, h => ⟨⟨197, by decide⟩, ⟨52, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 96, _, h => by omega
  | 97, _, h => ⟨⟨198, by decide⟩, ⟨45, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 98, _, h => ⟨⟨198, by decide⟩, ⟨67, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 99, _, h => by omega
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g1801 : (r : ℕ) → r < 100 → (1801+r)%3≠0 → Row (1801+r)
  | 0, _, h => ⟨⟨198, by decide⟩, ⟨70, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 1, _, h => ⟨⟨198, by decide⟩, ⟨60, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 2, _, h => by omega
  | 3, _, h => ⟨⟨198, by decide⟩, ⟨79, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 4, _, h => ⟨⟨199, by decide⟩, ⟨149, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 5, _, h => by omega
  | 6, _, h => ⟨⟨199, by decide⟩, ⟨148, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 7, _, h => ⟨⟨199, by decide⟩, ⟨65, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 8, _, h => by omega
  | 9, _, h => ⟨⟨199, by decide⟩, ⟨67, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 10, _, h => ⟨⟨199, by decide⟩, ⟨59, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 11, _, h => by omega
  | 12, _, h => ⟨⟨199, by decide⟩, ⟨72, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 13, _, h => ⟨⟨199, by decide⟩, ⟨79, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 14, _, h => by omega
  | 15, _, h => ⟨⟨200, by decide⟩, ⟨71, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 16, _, h => ⟨⟨200, by decide⟩, ⟨71, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 17, _, h => by omega
  | 18, _, h => ⟨⟨200, by decide⟩, ⟨65, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 19, _, h => ⟨⟨200, by decide⟩, ⟨73, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 20, _, h => by omega
  | 21, _, h => ⟨⟨200, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 22, _, h => ⟨⟨200, by decide⟩, ⟨61, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 23, _, h => by omega
  | 24, _, h => ⟨⟨200, by decide⟩, ⟨67, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 25, _, h => ⟨⟨201, by decide⟩, ⟨136, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 26, _, h => by omega
  | 27, _, h => ⟨⟨201, by decide⟩, ⟨262, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 28, _, h => ⟨⟨201, by decide⟩, ⟨71, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 29, _, h => by omega
  | 30, _, h => ⟨⟨201, by decide⟩, ⟨82, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 31, _, h => ⟨⟨201, by decide⟩, ⟨61, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 32, _, h => by omega
  | 33, _, h => ⟨⟨202, by decide⟩, ⟨69, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 34, _, h => ⟨⟨202, by decide⟩, ⟨69, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 35, _, h => by omega
  | 36, _, h => ⟨⟨202, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 37, _, h => ⟨⟨202, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 38, _, h => by omega
  | 39, _, h => ⟨⟨202, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 40, _, h => ⟨⟨202, by decide⟩, ⟨36, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 41, _, h => by omega
  | 42, _, h => ⟨⟨203, by decide⟩, ⟨76, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 43, _, h => ⟨⟨203, by decide⟩, ⟨65, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 44, _, h => by omega
  | 45, _, h => ⟨⟨203, by decide⟩, ⟨78, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 46, _, h => ⟨⟨203, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 47, _, h => by omega
  | 48, _, h => ⟨⟨203, by decide⟩, ⟨78, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 49, _, h => ⟨⟨203, by decide⟩, ⟨91, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 50, _, h => by omega
  | 51, _, h => ⟨⟨204, by decide⟩, ⟨69, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 52, _, h => ⟨⟨204, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 53, _, h => by omega
  | 54, _, h => ⟨⟨204, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 55, _, h => ⟨⟨204, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 56, _, h => by omega
  | 57, _, h => ⟨⟨204, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 58, _, h => ⟨⟨204, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 59, _, h => by omega
  | 60, _, h => ⟨⟨205, by decide⟩, ⟨108, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 61, _, h => ⟨⟨205, by decide⟩, ⟨75, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 62, _, h => by omega
  | 63, _, h => ⟨⟨205, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 64, _, h => ⟨⟨205, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 65, _, h => by omega
  | 66, _, h => ⟨⟨205, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 67, _, h => ⟨⟨205, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 68, _, h => by omega
  | 69, _, h => ⟨⟨206, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 70, _, h => ⟨⟨206, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 71, _, h => by omega
  | 72, _, h => ⟨⟨206, by decide⟩, ⟨23, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 73, _, h => ⟨⟨206, by decide⟩, ⟨22, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 74, _, h => by omega
  | 75, _, h => ⟨⟨206, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 76, _, h => ⟨⟨206, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 77, _, h => by omega
  | 78, _, h => ⟨⟨207, by decide⟩, ⟨70, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 79, _, h => ⟨⟨207, by decide⟩, ⟨64, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 80, _, h => by omega
  | 81, _, h => ⟨⟨207, by decide⟩, ⟨55, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 82, _, h => ⟨⟨207, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 83, _, h => by omega
  | 84, _, h => ⟨⟨207, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 85, _, h => ⟨⟨207, by decide⟩, ⟨40, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 86, _, h => by omega
  | 87, _, h => ⟨⟨208, by decide⟩, ⟨86, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 88, _, h => ⟨⟨208, by decide⟩, ⟨58, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 89, _, h => by omega
  | 90, _, h => ⟨⟨208, by decide⟩, ⟨69, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 91, _, h => ⟨⟨208, by decide⟩, ⟨69, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 92, _, h => by omega
  | 93, _, h => ⟨⟨208, by decide⟩, ⟨57, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 94, _, h => ⟨⟨209, by decide⟩, ⟨39, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 95, _, h => by omega
  | 96, _, h => ⟨⟨209, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 97, _, h => ⟨⟨209, by decide⟩, ⟨111, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 98, _, h => by omega
  | 99, _, h => ⟨⟨209, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | r+100, hr, _ => by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem g1901 : (r : ℕ) → r < 100 → (1901+r)%3≠0 → Row (1901+r)
  | 0, _, h => ⟨⟨209, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 1, _, h => by omega
  | 2, _, h => ⟨⟨209, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 3, _, h => ⟨⟨210, by decide⟩, ⟨127, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 4, _, h => by omega
  | 5, _, h => ⟨⟨210, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 6, _, h => ⟨⟨210, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 7, _, h => by omega
  | 8, _, h => ⟨⟨210, by decide⟩, ⟨58, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 9, _, h => ⟨⟨210, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 10, _, h => by omega
  | 11, _, h => ⟨⟨210, by decide⟩, ⟨33, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 12, _, h => ⟨⟨210, by decide⟩, ⟨35, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 13, _, h => by omega
  | 14, _, h => ⟨⟨211, by decide⟩, ⟨76, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 15, _, h => ⟨⟨211, by decide⟩, ⟨32, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 16, _, h => by omega
  | 17, _, h => ⟨⟨211, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 18, _, h => ⟨⟨211, by decide⟩, ⟨28, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 19, _, h => by omega
  | 20, _, h => ⟨⟨211, by decide⟩, ⟨30, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 21, _, h => ⟨⟨212, by decide⟩, ⟨71, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 22, _, h => by omega
  | 23, _, h => ⟨⟨212, by decide⟩, ⟨104, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 24, _, h => ⟨⟨212, by decide⟩, ⟨62, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 25, _, h => by omega
  | 26, _, h => ⟨⟨212, by decide⟩, ⟨29, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 27, _, h => ⟨⟨212, by decide⟩, ⟨63, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 28, _, h => by omega
  | 29, _, h => ⟨⟨212, by decide⟩, ⟨34, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 30, _, h => ⟨⟨212, by decide⟩, ⟨75, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 31, _, h => by omega
  | 32, _, h => ⟨⟨213, by decide⟩, ⟨67, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 33, _, h => ⟨⟨213, by decide⟩, ⟨62, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 34, _, h => by omega
  | 35, _, h => ⟨⟨213, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 36, _, h => ⟨⟨213, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 37, _, h => by omega
  | 38, _, h => ⟨⟨213, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 39, _, h => ⟨⟨213, by decide⟩, ⟨44, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 40, _, h => by omega
  | 41, _, h => ⟨⟨214, by decide⟩, ⟨163, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 42, _, h => ⟨⟨214, by decide⟩, ⟨58, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 43, _, h => by omega
  | 44, _, h => ⟨⟨214, by decide⟩, ⟨52, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 45, _, h => ⟨⟨214, by decide⟩, ⟨71, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 46, _, h => by omega
  | 47, _, h => ⟨⟨214, by decide⟩, ⟨47, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 48, _, h => ⟨⟨214, by decide⟩, ⟨41, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 49, _, h => by omega
  | 50, _, h => ⟨⟨215, by decide⟩, ⟨67, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 51, _, h => ⟨⟨215, by decide⟩, ⟨71, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 52, _, h => by omega
  | 53, _, h => ⟨⟨215, by decide⟩, ⟨55, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 54, _, h => ⟨⟨215, by decide⟩, ⟨55, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 55, _, h => by omega
  | 56, _, h => ⟨⟨215, by decide⟩, ⟨62, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 57, _, h => ⟨⟨215, by decide⟩, ⟨62, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 58, _, h => by omega
  | 59, _, h => ⟨⟨216, by decide⟩, ⟨104, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 60, _, h => ⟨⟨216, by decide⟩, ⟨55, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 61, _, h => by omega
  | 62, _, h => ⟨⟨216, by decide⟩, ⟨59, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 63, _, h => ⟨⟨216, by decide⟩, ⟨54, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 64, _, h => by omega
  | 65, _, h => ⟨⟨216, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 66, _, h => ⟨⟨216, by decide⟩, ⟨37, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 67, _, h => by omega
  | 68, _, h => ⟨⟨217, by decide⟩, ⟨88, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 69, _, h => ⟨⟨217, by decide⟩, ⟨53, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 70, _, h => by omega
  | 71, _, h => ⟨⟨217, by decide⟩, ⟨76, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 72, _, h => ⟨⟨217, by decide⟩, ⟨58, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 73, _, h => by omega
  | 74, _, h => ⟨⟨217, by decide⟩, ⟨42, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 75, _, h => ⟨⟨217, by decide⟩, ⟨46, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 76, _, h => by omega
  | 77, _, h => ⟨⟨218, by decide⟩, ⟨127, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 78, _, h => ⟨⟨218, by decide⟩, ⟨65, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 79, _, h => by omega
  | 80, _, h => ⟨⟨218, by decide⟩, ⟨66, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 81, _, h => ⟨⟨218, by decide⟩, ⟨65, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 82, _, h => by omega
  | 83, _, h => ⟨⟨218, by decide⟩, ⟨62, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 84, _, h => ⟨⟨218, by decide⟩, ⟨58, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 85, _, h => by omega
  | 86, _, h => ⟨⟨218, by decide⟩, ⟨67, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 87, _, h => ⟨⟨218, by decide⟩, ⟨71, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 88, _, h => by omega
  | 89, _, h => ⟨⟨219, by decide⟩, ⟨171, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 90, _, h => ⟨⟨219, by decide⟩, ⟨240, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 91, _, h => by omega
  | 92, _, h => ⟨⟨219, by decide⟩, ⟨101, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 93, _, h => ⟨⟨219, by decide⟩, ⟨65, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 94, _, h => by omega
  | 95, _, h => ⟨⟨220, by decide⟩, ⟨38, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 96, _, h => ⟨⟨220, by decide⟩, ⟨97, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 97, _, h => by omega
  | 98, _, h => ⟨⟨220, by decide⟩, ⟨69, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | 99, _, h => ⟨⟨220, by decide⟩, ⟨43, by decide⟩, by as_aux_lemma => decide +kernel⟩
  | r+100, hr, _ => by omega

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

end OMA.A065075Finite

theorem OMA.solution : OMA.R_oeis_a065075_R1.H1 := OMA.A065075Finite.finite_coverage
