import Jacobson.UniversalVarianceIntegerMixedStates.Entry07
import Jacobson.UniversalVarianceIntegerTables.Grids07
import Jacobson.CertificateUniversalVarianceRootGroups
import Jacobson.CertificateRootedWindowStream

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private noncomputable def checked07_00_cell (row column : Nat) : Bool :=
  StateStream.matchesPackedFused 72 (IntegerTables.window07_00.atOffset row column) (NumericalData.group07.atCodes entry07 (IntegerTables.window07_00.first+row) column)

private theorem checked07_00_row0_from0 :
    (List.range' 0 2).all (checked07_00_cell 0) = true := by
  decide +kernel

private theorem checked07_00_row0_from2 :
    (List.range' 2 2).all (checked07_00_cell 0) = true := by
  decide +kernel

private theorem checked07_00_row0_from4 :
    (List.range' 4 2).all (checked07_00_cell 0) = true := by
  decide +kernel

private theorem checked07_00_row0_from6 :
    (List.range' 6 2).all (checked07_00_cell 0) = true := by
  decide +kernel

private theorem checked07_00_row0_from8 :
    (List.range' 8 2).all (checked07_00_cell 0) = true := by
  decide +kernel

private theorem checked07_00_row0_from10 :
    (List.range' 10 2).all (checked07_00_cell 0) = true := by
  decide +kernel

private theorem checked07_00_row0_from12 :
    (List.range' 12 2).all (checked07_00_cell 0) = true := by
  decide +kernel

private theorem checked07_00_row0_from14 :
    (List.range' 14 2).all (checked07_00_cell 0) = true := by
  decide +kernel

private theorem checked07_00_row0 : (List.range 16).all (checked07_00_cell 0) = true := by
  rw [show List.range 16 = List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 ++ List.range' 8 2 ++ List.range' 10 2 ++ List.range' 12 2 ++ List.range' 14 2 from by decide]
  simp only [List.all_append, Bool.and_self, checked07_00_row0_from0, checked07_00_row0_from2, checked07_00_row0_from4, checked07_00_row0_from6, checked07_00_row0_from8, checked07_00_row0_from10, checked07_00_row0_from12, checked07_00_row0_from14]

private theorem checked07_00_row1_from0 :
    (List.range' 0 2).all (checked07_00_cell 1) = true := by
  decide +kernel

private theorem checked07_00_row1_from2 :
    (List.range' 2 2).all (checked07_00_cell 1) = true := by
  decide +kernel

private theorem checked07_00_row1_from4 :
    (List.range' 4 2).all (checked07_00_cell 1) = true := by
  decide +kernel

private theorem checked07_00_row1_from6 :
    (List.range' 6 2).all (checked07_00_cell 1) = true := by
  decide +kernel

private theorem checked07_00_row1_from8 :
    (List.range' 8 2).all (checked07_00_cell 1) = true := by
  decide +kernel

private theorem checked07_00_row1_from10 :
    (List.range' 10 2).all (checked07_00_cell 1) = true := by
  decide +kernel

private theorem checked07_00_row1_from12 :
    (List.range' 12 2).all (checked07_00_cell 1) = true := by
  decide +kernel

private theorem checked07_00_row1_from14 :
    (List.range' 14 2).all (checked07_00_cell 1) = true := by
  decide +kernel

private theorem checked07_00_row1 : (List.range 16).all (checked07_00_cell 1) = true := by
  rw [show List.range 16 = List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 ++ List.range' 8 2 ++ List.range' 10 2 ++ List.range' 12 2 ++ List.range' 14 2 from by decide]
  simp only [List.all_append, Bool.and_self, checked07_00_row1_from0, checked07_00_row1_from2, checked07_00_row1_from4, checked07_00_row1_from6, checked07_00_row1_from8, checked07_00_row1_from10, checked07_00_row1_from12, checked07_00_row1_from14]

theorem checked07_00 : StateStream.check 72 NumericalData.group07 IntegerTables.window07_00 entry07 = true := by
  change (List.range 2).all (fun row => (List.range 16).all (checked07_00_cell row)) = true
  rw [show List.range 2 = [0, 1] from by decide]
  simp only [List.all_cons, List.all_nil, Bool.and_self, checked07_00_row0, checked07_00_row1]
private noncomputable def checked07_02_cell (row column : Nat) : Bool :=
  StateStream.matchesPackedFused 72 (IntegerTables.window07_02.atOffset row column) (NumericalData.group07.atCodes entry07 (IntegerTables.window07_02.first+row) column)

private theorem checked07_02_row0_from0 :
    (List.range' 0 2).all (checked07_02_cell 0) = true := by
  decide +kernel

private theorem checked07_02_row0_from2 :
    (List.range' 2 2).all (checked07_02_cell 0) = true := by
  decide +kernel

private theorem checked07_02_row0_from4 :
    (List.range' 4 2).all (checked07_02_cell 0) = true := by
  decide +kernel

private theorem checked07_02_row0_from6 :
    (List.range' 6 2).all (checked07_02_cell 0) = true := by
  decide +kernel

private theorem checked07_02_row0_from8 :
    (List.range' 8 2).all (checked07_02_cell 0) = true := by
  decide +kernel

private theorem checked07_02_row0_from10 :
    (List.range' 10 2).all (checked07_02_cell 0) = true := by
  decide +kernel

private theorem checked07_02_row0_from12 :
    (List.range' 12 2).all (checked07_02_cell 0) = true := by
  decide +kernel

private theorem checked07_02_row0_from14 :
    (List.range' 14 2).all (checked07_02_cell 0) = true := by
  decide +kernel

private theorem checked07_02_row0 : (List.range 16).all (checked07_02_cell 0) = true := by
  rw [show List.range 16 = List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 ++ List.range' 8 2 ++ List.range' 10 2 ++ List.range' 12 2 ++ List.range' 14 2 from by decide]
  simp only [List.all_append, Bool.and_self, checked07_02_row0_from0, checked07_02_row0_from2, checked07_02_row0_from4, checked07_02_row0_from6, checked07_02_row0_from8, checked07_02_row0_from10, checked07_02_row0_from12, checked07_02_row0_from14]

private theorem checked07_02_row1_from0 :
    (List.range' 0 2).all (checked07_02_cell 1) = true := by
  decide +kernel

private theorem checked07_02_row1_from2 :
    (List.range' 2 2).all (checked07_02_cell 1) = true := by
  decide +kernel

private theorem checked07_02_row1_from4 :
    (List.range' 4 2).all (checked07_02_cell 1) = true := by
  decide +kernel

private theorem checked07_02_row1_from6 :
    (List.range' 6 2).all (checked07_02_cell 1) = true := by
  decide +kernel

private theorem checked07_02_row1_from8 :
    (List.range' 8 2).all (checked07_02_cell 1) = true := by
  decide +kernel

private theorem checked07_02_row1_from10 :
    (List.range' 10 2).all (checked07_02_cell 1) = true := by
  decide +kernel

private theorem checked07_02_row1_from12 :
    (List.range' 12 2).all (checked07_02_cell 1) = true := by
  decide +kernel

private theorem checked07_02_row1_from14 :
    (List.range' 14 2).all (checked07_02_cell 1) = true := by
  decide +kernel

private theorem checked07_02_row1 : (List.range 16).all (checked07_02_cell 1) = true := by
  rw [show List.range 16 = List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 ++ List.range' 8 2 ++ List.range' 10 2 ++ List.range' 12 2 ++ List.range' 14 2 from by decide]
  simp only [List.all_append, Bool.and_self, checked07_02_row1_from0, checked07_02_row1_from2, checked07_02_row1_from4, checked07_02_row1_from6, checked07_02_row1_from8, checked07_02_row1_from10, checked07_02_row1_from12, checked07_02_row1_from14]

theorem checked07_02 : StateStream.check 72 NumericalData.group07 IntegerTables.window07_02 entry07 = true := by
  change (List.range 2).all (fun row => (List.range 16).all (checked07_02_cell row)) = true
  rw [show List.range 2 = [0, 1] from by decide]
  simp only [List.all_cons, List.all_nil, Bool.and_self, checked07_02_row0, checked07_02_row1]
private noncomputable def checked07_04_cell (row column : Nat) : Bool :=
  StateStream.matchesPackedFused 72 (IntegerTables.window07_04.atOffset row column) (NumericalData.group07.atCodes entry07 (IntegerTables.window07_04.first+row) column)

private theorem checked07_04_row0_from0 :
    (List.range' 0 2).all (checked07_04_cell 0) = true := by
  decide +kernel

private theorem checked07_04_row0_from2 :
    (List.range' 2 2).all (checked07_04_cell 0) = true := by
  decide +kernel

private theorem checked07_04_row0_from4 :
    (List.range' 4 2).all (checked07_04_cell 0) = true := by
  decide +kernel

private theorem checked07_04_row0_from6 :
    (List.range' 6 2).all (checked07_04_cell 0) = true := by
  decide +kernel

private theorem checked07_04_row0_from8 :
    (List.range' 8 2).all (checked07_04_cell 0) = true := by
  decide +kernel

private theorem checked07_04_row0_from10 :
    (List.range' 10 2).all (checked07_04_cell 0) = true := by
  decide +kernel

private theorem checked07_04_row0_from12 :
    (List.range' 12 2).all (checked07_04_cell 0) = true := by
  decide +kernel

private theorem checked07_04_row0_from14 :
    (List.range' 14 2).all (checked07_04_cell 0) = true := by
  decide +kernel

private theorem checked07_04_row0 : (List.range 16).all (checked07_04_cell 0) = true := by
  rw [show List.range 16 = List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 ++ List.range' 8 2 ++ List.range' 10 2 ++ List.range' 12 2 ++ List.range' 14 2 from by decide]
  simp only [List.all_append, Bool.and_self, checked07_04_row0_from0, checked07_04_row0_from2, checked07_04_row0_from4, checked07_04_row0_from6, checked07_04_row0_from8, checked07_04_row0_from10, checked07_04_row0_from12, checked07_04_row0_from14]

private theorem checked07_04_row1_from0 :
    (List.range' 0 2).all (checked07_04_cell 1) = true := by
  decide +kernel

private theorem checked07_04_row1_from2 :
    (List.range' 2 2).all (checked07_04_cell 1) = true := by
  decide +kernel

private theorem checked07_04_row1_from4 :
    (List.range' 4 2).all (checked07_04_cell 1) = true := by
  decide +kernel

private theorem checked07_04_row1_from6 :
    (List.range' 6 2).all (checked07_04_cell 1) = true := by
  decide +kernel

private theorem checked07_04_row1_from8 :
    (List.range' 8 2).all (checked07_04_cell 1) = true := by
  decide +kernel

private theorem checked07_04_row1_from10 :
    (List.range' 10 2).all (checked07_04_cell 1) = true := by
  decide +kernel

private theorem checked07_04_row1_from12 :
    (List.range' 12 2).all (checked07_04_cell 1) = true := by
  decide +kernel

private theorem checked07_04_row1_from14 :
    (List.range' 14 2).all (checked07_04_cell 1) = true := by
  decide +kernel

private theorem checked07_04_row1 : (List.range 16).all (checked07_04_cell 1) = true := by
  rw [show List.range 16 = List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 ++ List.range' 8 2 ++ List.range' 10 2 ++ List.range' 12 2 ++ List.range' 14 2 from by decide]
  simp only [List.all_append, Bool.and_self, checked07_04_row1_from0, checked07_04_row1_from2, checked07_04_row1_from4, checked07_04_row1_from6, checked07_04_row1_from8, checked07_04_row1_from10, checked07_04_row1_from12, checked07_04_row1_from14]

theorem checked07_04 : StateStream.check 72 NumericalData.group07 IntegerTables.window07_04 entry07 = true := by
  change (List.range 2).all (fun row => (List.range 16).all (checked07_04_cell row)) = true
  rw [show List.range 2 = [0, 1] from by decide]
  simp only [List.all_cons, List.all_nil, Bool.and_self, checked07_04_row0, checked07_04_row1]
private noncomputable def checked07_06_cell (row column : Nat) : Bool :=
  StateStream.matchesPackedFused 72 (IntegerTables.window07_06.atOffset row column) (NumericalData.group07.atCodes entry07 (IntegerTables.window07_06.first+row) column)

private theorem checked07_06_row0_from0 :
    (List.range' 0 2).all (checked07_06_cell 0) = true := by
  decide +kernel

private theorem checked07_06_row0_from2 :
    (List.range' 2 2).all (checked07_06_cell 0) = true := by
  decide +kernel

private theorem checked07_06_row0_from4 :
    (List.range' 4 2).all (checked07_06_cell 0) = true := by
  decide +kernel

private theorem checked07_06_row0_from6 :
    (List.range' 6 2).all (checked07_06_cell 0) = true := by
  decide +kernel

private theorem checked07_06_row0_from8 :
    (List.range' 8 2).all (checked07_06_cell 0) = true := by
  decide +kernel

private theorem checked07_06_row0_from10 :
    (List.range' 10 2).all (checked07_06_cell 0) = true := by
  decide +kernel

private theorem checked07_06_row0_from12 :
    (List.range' 12 2).all (checked07_06_cell 0) = true := by
  decide +kernel

private theorem checked07_06_row0_from14 :
    (List.range' 14 2).all (checked07_06_cell 0) = true := by
  decide +kernel

private theorem checked07_06_row0 : (List.range 16).all (checked07_06_cell 0) = true := by
  rw [show List.range 16 = List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 ++ List.range' 8 2 ++ List.range' 10 2 ++ List.range' 12 2 ++ List.range' 14 2 from by decide]
  simp only [List.all_append, Bool.and_self, checked07_06_row0_from0, checked07_06_row0_from2, checked07_06_row0_from4, checked07_06_row0_from6, checked07_06_row0_from8, checked07_06_row0_from10, checked07_06_row0_from12, checked07_06_row0_from14]

private theorem checked07_06_row1_from0 :
    (List.range' 0 2).all (checked07_06_cell 1) = true := by
  decide +kernel

private theorem checked07_06_row1_from2 :
    (List.range' 2 2).all (checked07_06_cell 1) = true := by
  decide +kernel

private theorem checked07_06_row1_from4 :
    (List.range' 4 2).all (checked07_06_cell 1) = true := by
  decide +kernel

private theorem checked07_06_row1_from6 :
    (List.range' 6 2).all (checked07_06_cell 1) = true := by
  decide +kernel

private theorem checked07_06_row1_from8 :
    (List.range' 8 2).all (checked07_06_cell 1) = true := by
  decide +kernel

private theorem checked07_06_row1_from10 :
    (List.range' 10 2).all (checked07_06_cell 1) = true := by
  decide +kernel

private theorem checked07_06_row1_from12 :
    (List.range' 12 2).all (checked07_06_cell 1) = true := by
  decide +kernel

private theorem checked07_06_row1_from14 :
    (List.range' 14 2).all (checked07_06_cell 1) = true := by
  decide +kernel

private theorem checked07_06_row1 : (List.range 16).all (checked07_06_cell 1) = true := by
  rw [show List.range 16 = List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 ++ List.range' 8 2 ++ List.range' 10 2 ++ List.range' 12 2 ++ List.range' 14 2 from by decide]
  simp only [List.all_append, Bool.and_self, checked07_06_row1_from0, checked07_06_row1_from2, checked07_06_row1_from4, checked07_06_row1_from6, checked07_06_row1_from8, checked07_06_row1_from10, checked07_06_row1_from12, checked07_06_row1_from14]

theorem checked07_06 : StateStream.check 72 NumericalData.group07 IntegerTables.window07_06 entry07 = true := by
  change (List.range 2).all (fun row => (List.range 16).all (checked07_06_cell row)) = true
  rw [show List.range 2 = [0, 1] from by decide]
  simp only [List.all_cons, List.all_nil, Bool.and_self, checked07_06_row0, checked07_06_row1]

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
