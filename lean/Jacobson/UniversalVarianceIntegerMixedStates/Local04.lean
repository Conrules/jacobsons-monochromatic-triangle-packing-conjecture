import Jacobson.CertificateRootedStateComparisonSound
import Jacobson.UniversalVarianceIntegerTables.Tables
import Jacobson.UniversalVarianceIntegerMixedStates.Check04_00
import Jacobson.UniversalVarianceIntegerMixedStates.Check04_02
import Jacobson.UniversalVarianceIntegerMixedStates.Check04_04
import Jacobson.UniversalVarianceIntegerMixedStates.Check04_06
import Jacobson.UniversalVarianceIntegerMixedStates.Check04_08
import Jacobson.UniversalVarianceIntegerMixedStates.Check04_10
import Jacobson.UniversalVarianceIntegerMixedStates.Check04_12
import Jacobson.UniversalVarianceIntegerMixedStates.Check04_14

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem shape04 : NumericalData.group04.Shape := by
  intro f hf
  have h : NumericalData.group04.families.all (fun o =>
    decide (o.1.layout = NumericalData.group04.layout ∧ o.1.rootMask = NumericalData.group04.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
theorem local_correct04 : IntegerTables.table04.Correct NumericalData.group04 entry04 := by
  apply StateTable.correct_of_window_values _ _ _ rfl rfl (by decide +kernel)
  intro w hw
  simp only [IntegerTables.table04,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact StateWindow.values_of_packed checked04_00
  · exact StateWindow.values_of_packed checked04_02
  · exact StateWindow.values_of_packed checked04_04
  · exact StateWindow.values_of_packed checked04_06
  · exact StateWindow.values_of_packed checked04_08
  · exact StateWindow.values_of_packed checked04_10
  · exact StateWindow.values_of_packed checked04_12
  · exact StateWindow.values_of_packed checked04_14
#print axioms local_correct04

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
