import PowerfulPrimitiveSum
namespace OMA.SquarefulSum
open Nat AdditiveCombinatorics Finset.HasAntidiagonal

theorem distinct_first_of_increasing (rows : List RepWitness)
    (h : (rows.map (fun w => w.pair.1)).IsChain (· < ·)) : (rows.map (fun w => w.pair.1)).Nodup :=
  (List.isChain_iff_pairwise.mp h).imp (fun lt => ne_of_lt lt)

theorem cert_primitive_lower (n : ℕ) (rows : List RepWitness)
    (ok : rows.all (fun w => decide (w.pair.1+w.pair.2=n ∧ 0<w.pair.1 ∧ 0<w.pair.2 ∧ w.pair.1.Coprime w.pair.2))=true)
    (increasing : (rows.map (fun w => w.pair.1)).IsChain (· < ·)) :
    rows.length ≤ (primitivePairs 1 n).card := by
  classical
  have nd : (rows.map RepWitness.pair).Nodup := by
    apply List.Nodup.of_map Prod.fst
    simpa [List.map_map,Function.comp_def] using distinct_first_of_increasing rows increasing
  calc rows.length = (rows.map RepWitness.pair).toFinset.card := by simp [List.toFinset_card_of_nodup nd]
       _ ≤ _ := by
         apply Finset.card_le_card
         intro z hz
         obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
         obtain ⟨sum,pa,pb,co⟩ := of_decide_eq_true ((List.all_eq_true.mp ok) w hw)
         apply Finset.mem_filter.mpr
         exact ⟨mem_antidiagonal.mpr sum,pa,pb,co,
            fun p hp _ hd => (powerful_iff _).mp (square_cube_powerful w.a w.b) p hp hd,
            fun p hp _ hd => (powerful_iff _).mp (square_cube_powerful w.c w.d) p hp hd⟩

#print axioms cert_primitive_lower
end OMA.SquarefulSum
