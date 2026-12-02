import Gap10R00Initial
import Gap10R01Initial
import Gap10R02Initial
import Gap10R03Initial
import Gap10R04Initial
import Gap10R05Initial
import Gap10R06Initial
import Gap10R07Initial
import Gap10R08Initial
import Gap10R09Initial
import Gap10R10Initial
import Gap10R11Initial
import Gap10R12Initial
import Gap10R13Initial
import Gap10Final
namespace OMA.ShuffleGapTable
open OMA.S_oeis_a384728
theorem initialAll : Initial := by
  intro r d
  fin_cases r
  · exact R00.initial d
  · exact R01.initial d
  · exact R02.initial d
  · exact R03.initial d
  · exact R04.initial d
  · exact R05.initial d
  · exact R06.initial d
  · exact R07.initial d
  · exact R08.initial d
  · exact R09.initial d
  · exact R10.initial d
  · exact R11.initial d
  · exact R12.initial d
  · exact R13.initial d
theorem eventual119 (n : ℕ) (hn:119≤n) :
    ∃ y : Fin (2*n)→Fin 2, a n<numRoots y := window119 initialAll n hn
end OMA.ShuffleGapTable
#print axioms OMA.ShuffleGapTable.eventual119
