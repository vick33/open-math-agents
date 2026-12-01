import QuarticCover
namespace QuarticSix
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
private def tag (b : Fin 64) (i : Fin 6) := b.val.testBit i.val
private def threeOrAlternates (p : Equiv.Perm (Fin 6)) : Bool :=
  (List.finRange 6).any (fun i => p i == i) ||
  (List.finRange 6).all (fun i => p (p (p i)) == i) ||
  (List.finRange 64).any (fun b =>
    (List.finRange 6).all (fun i => tag b (p i) != tag b i))

theorem enumerate : ∀ p : Equiv.Perm (Fin 6), threeOrAlternates p = true := by decide +kernel
#print axioms enumerate
open QuarticCover
/-- Each counterexample has two 3-cycles above the distinguished pentagon. -/
theorem six_sheeted_obstruction (L : Voltage (Fin 6)) (large : 6 ≤ (lift L).egirth)
    (bad : ¬ (lift L).Colorable 3) :
    (∀ i, pentagonMonodromy L i ≠ i) ∧
    ∀ i, pentagonMonodromy L (pentagonMonodromy L (pentagonMonodromy L i)) = i := by
  let p := pentagonMonodromy L
  have h := enumerate p
  simp [threeOrAlternates] at h
  refine ⟨pentagon_no_fixed L large, ?_⟩
  rcases h with (⟨i,hi⟩ | cube) | ⟨b,hb⟩
  · exact False.elim (pentagon_no_fixed L large i hi)
  · exact cube
  · apply False.elim (bad ?_)
    apply color_of_alternation L (tag b)
    intro i
    have ne := hb i
    change tag b (p i) = !(tag b i)
    cases a : tag b (p i) <;> cases c : tag b i <;> simp_all
#print axioms six_sheeted_obstruction
end QuarticSix
