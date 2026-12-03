import Jacobson.UniversalVarianceIntegerMixedStates.Entry03
import Jacobson.UniversalVarianceIntegerTables.Grids03
import Jacobson.CertificateUniversalVarianceRootGroups
import Jacobson.CertificateRootedStateComparison

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private noncomputable def checked03_06_cell (row column : Nat) : Bool :=
  PackedPolynomial.matchesPacked 100 (IntegerTables.window03_06.atOffset row column) (NumericalData.group03.atCodes entry03 (IntegerTables.window03_06.first+row) column)

private theorem checked03_06_row0_from0 :
    (List.range' 0 2).all (checked03_06_cell 0) = true := by
  decide +kernel

private theorem checked03_06_row0_from2 :
    (List.range' 2 2).all (checked03_06_cell 0) = true := by
  decide +kernel

private theorem checked03_06_row0_from4 :
    (List.range' 4 2).all (checked03_06_cell 0) = true := by
  decide +kernel

private theorem checked03_06_row0_from6 :
    (List.range' 6 2).all (checked03_06_cell 0) = true := by
  decide +kernel

private theorem checked03_06_row0_from8 :
    (List.range' 8 2).all (checked03_06_cell 0) = true := by
  decide +kernel

private theorem checked03_06_row0_from10 :
    (List.range' 10 2).all (checked03_06_cell 0) = true := by
  decide +kernel

private theorem checked03_06_row0_from12 :
    (List.range' 12 2).all (checked03_06_cell 0) = true := by
  decide +kernel

private theorem checked03_06_row0_from14 :
    (List.range' 14 2).all (checked03_06_cell 0) = true := by
  decide +kernel

private theorem checked03_06_row0 : (List.range 16).all (checked03_06_cell 0) = true := by
  rw [show List.range 16 = List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 ++ List.range' 8 2 ++ List.range' 10 2 ++ List.range' 12 2 ++ List.range' 14 2 from by decide]
  simp only [List.all_append, Bool.and_self, checked03_06_row0_from0, checked03_06_row0_from2, checked03_06_row0_from4, checked03_06_row0_from6, checked03_06_row0_from8, checked03_06_row0_from10, checked03_06_row0_from12, checked03_06_row0_from14]

private theorem checked03_06_row1_from0 :
    (List.range' 0 2).all (checked03_06_cell 1) = true := by
  decide +kernel

private theorem checked03_06_row1_from2 :
    (List.range' 2 2).all (checked03_06_cell 1) = true := by
  decide +kernel

private theorem checked03_06_row1_from4 :
    (List.range' 4 2).all (checked03_06_cell 1) = true := by
  decide +kernel

private theorem checked03_06_row1_from6 :
    (List.range' 6 2).all (checked03_06_cell 1) = true := by
  decide +kernel

private theorem checked03_06_row1_from8 :
    (List.range' 8 2).all (checked03_06_cell 1) = true := by
  decide +kernel

private theorem checked03_06_row1_from10 :
    (List.range' 10 2).all (checked03_06_cell 1) = true := by
  decide +kernel

private theorem checked03_06_row1_from12 :
    (List.range' 12 2).all (checked03_06_cell 1) = true := by
  decide +kernel

private theorem checked03_06_row1_from14 :
    (List.range' 14 2).all (checked03_06_cell 1) = true := by
  decide +kernel

private theorem checked03_06_row1 : (List.range 16).all (checked03_06_cell 1) = true := by
  rw [show List.range 16 = List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 ++ List.range' 8 2 ++ List.range' 10 2 ++ List.range' 12 2 ++ List.range' 14 2 from by decide]
  simp only [List.all_append, Bool.and_self, checked03_06_row1_from0, checked03_06_row1_from2, checked03_06_row1_from4, checked03_06_row1_from6, checked03_06_row1_from8, checked03_06_row1_from10, checked03_06_row1_from12, checked03_06_row1_from14]

theorem checked03_06 : checkWindowPacked 100 NumericalData.group03 IntegerTables.window03_06 entry03 = true := by
  change (List.range 2).all (fun row => (List.range 16).all (checked03_06_cell row)) = true
  rw [show List.range 2 = [0, 1] from by decide]
  simp only [List.all_cons, List.all_nil, Bool.and_self, checked03_06_row0, checked03_06_row1]

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
