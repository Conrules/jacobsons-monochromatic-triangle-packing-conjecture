import Jacobson.CertificateRootedStateComparisonSound
import Jacobson.UniversalVarianceIntegerTables.Tables
import Jacobson.UniversalVarianceIntegerMixedStates.Check03_00
import Jacobson.UniversalVarianceIntegerMixedStates.Check03_02
import Jacobson.UniversalVarianceIntegerMixedStates.Check03_04
import Jacobson.UniversalVarianceIntegerMixedStates.Check03_06
import Jacobson.UniversalVarianceIntegerMixedStates.Check03_08
import Jacobson.UniversalVarianceIntegerMixedStates.Check03_10
import Jacobson.UniversalVarianceIntegerMixedStates.Check03_12
import Jacobson.UniversalVarianceIntegerMixedStates.Check03_14

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem shape03 : NumericalData.group03.Shape := by
  intro f hf
  have h : NumericalData.group03.families.all (fun o =>
    decide (o.1.layout = NumericalData.group03.layout ∧ o.1.rootMask = NumericalData.group03.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
theorem local_correct03 : IntegerTables.table03.Correct NumericalData.group03 entry03 := by
  apply StateTable.correct_of_window_values _ _ _ rfl rfl (by decide +kernel)
  intro w hw
  simp only [IntegerTables.table03,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact StateWindow.values_of_packed checked03_00
  · exact StateWindow.values_of_packed checked03_02
  · exact StateWindow.values_of_packed checked03_04
  · exact StateWindow.values_of_packed checked03_06
  · exact StateWindow.values_of_packed checked03_08
  · exact StateWindow.values_of_packed checked03_10
  · exact StateWindow.values_of_packed checked03_12
  · exact StateWindow.values_of_packed checked03_14
#print axioms local_correct03

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
