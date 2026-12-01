import AllEdges
import CentralComplete
import OverlapG00Complete
import OverlapG01Complete
import OverlapG02Complete
import OverlapG03Complete
import OverlapG04Complete
import OverlapG05Complete
import OverlapG06Complete
import OverlapG07Complete
import OverlapG08Complete
import OverlapG09Complete
import OverlapG10Complete
import OverlapG11Complete
import OverlapG12Complete
import OverlapG13Complete
namespace OMA.ShuffleOverlap
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleCentralRun OMA.ShuffleSparse
theorem centralGap00 : IntegerSchur (fun (r q : Word 0) => nearNat (ambient OMA.ShuffleCentralRun.runs) 14 (List.ofFn r) (List.ofFn q)) 910200 10000 := OverlapG00.matrix allEdges
#print axioms centralGap00
theorem centralGap01 : IntegerSchur (fun (r q : Word 1) => nearNat (ambient OMA.ShuffleCentralRun.runs) 13 (List.ofFn r) (List.ofFn q)) 0 10000 := OverlapG01.matrix allEdges
#print axioms centralGap01
theorem centralGap02 : IntegerSchur (fun (r q : Word 2) => nearNat (ambient OMA.ShuffleCentralRun.runs) 12 (List.ofFn r) (List.ofFn q)) 1276399 10000 := OverlapG02.matrix allEdges
#print axioms centralGap02
theorem centralGap03 : IntegerSchur (fun (r q : Word 3) => nearNat (ambient OMA.ShuffleCentralRun.runs) 11 (List.ofFn r) (List.ofFn q)) 286455 10000 := OverlapG03.matrix allEdges
#print axioms centralGap03
theorem centralGap04 : IntegerSchur (fun (r q : Word 4) => nearNat (ambient OMA.ShuffleCentralRun.runs) 10 (List.ofFn r) (List.ofFn q)) 959589 10000 := OverlapG04.matrix allEdges
#print axioms centralGap04
theorem centralGap05 : IntegerSchur (fun (r q : Word 5) => nearNat (ambient OMA.ShuffleCentralRun.runs) 9 (List.ofFn r) (List.ofFn q)) 424780 10000 := OverlapG05.matrix allEdges
#print axioms centralGap05
theorem centralGap06 : IntegerSchur (fun (r q : Word 6) => nearNat (ambient OMA.ShuffleCentralRun.runs) 8 (List.ofFn r) (List.ofFn q)) 862866 10000 := OverlapG06.matrix allEdges
#print axioms centralGap06
theorem centralGap07 : IntegerSchur (fun (r q : Word 7) => nearNat (ambient OMA.ShuffleCentralRun.runs) 7 (List.ofFn r) (List.ofFn q)) 511516 10000 := OverlapG07.matrix allEdges
#print axioms centralGap07
theorem centralGap08 : IntegerSchur (fun (r q : Word 8) => nearNat (ambient OMA.ShuffleCentralRun.runs) 6 (List.ofFn r) (List.ofFn q)) 696726 10000 := OverlapG08.matrix allEdges
#print axioms centralGap08
theorem centralGap09 : IntegerSchur (fun (r q : Word 9) => nearNat (ambient OMA.ShuffleCentralRun.runs) 5 (List.ofFn r) (List.ofFn q)) 558488 10000 := OverlapG09.matrix allEdges
#print axioms centralGap09
theorem centralGap10 : IntegerSchur (fun (r q : Word 10) => nearNat (ambient OMA.ShuffleCentralRun.runs) 4 (List.ofFn r) (List.ofFn q)) 689860 10000 := OverlapG10.matrix allEdges
#print axioms centralGap10
theorem centralGap11 : IntegerSchur (fun (r q : Word 11) => nearNat (ambient OMA.ShuffleCentralRun.runs) 3 (List.ofFn r) (List.ofFn q)) 596179 10000 := OverlapG11.matrix allEdges
#print axioms centralGap11
theorem centralGap12 : IntegerSchur (fun (r q : Word 12) => nearNat (ambient OMA.ShuffleCentralRun.runs) 2 (List.ofFn r) (List.ofFn q)) 609085 10000 := OverlapG12.matrix allEdges
#print axioms centralGap12
theorem centralGap13 : IntegerSchur (fun (r q : Word 13) => nearNat (ambient OMA.ShuffleCentralRun.runs) 1 (List.ofFn r) (List.ofFn q)) 572960 10000 := OverlapG13.matrix allEdges
#print axioms centralGap13
theorem centralGap14 : IntegerSchur (fun (r q : Word 14) => natPair (ambient OMA.ShuffleCentralRun.runs) (List.ofFn r) (List.ofFn q)) 761917 10000 := OMA.ShuffleCentralRun.central_schur
#print axioms centralGap14
end OMA.ShuffleOverlap
