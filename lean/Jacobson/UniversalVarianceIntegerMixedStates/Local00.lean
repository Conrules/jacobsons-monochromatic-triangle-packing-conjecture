import Jacobson.CertificateRootedStateComparisonSound
import Jacobson.UniversalVarianceIntegerTables.Tables
import Jacobson.UniversalVarianceIntegerMixedStates.Check00_00
import Jacobson.UniversalVarianceIntegerMixedStates.Check00_04

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem shape00 : NumericalData.group00.Shape := by
  intro f hf
  have h : NumericalData.group00.families.all (fun o =>
    decide (o.1.layout = NumericalData.group00.layout ∧ o.1.rootMask = NumericalData.group00.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
theorem local_correct00 : IntegerTables.table00.Correct NumericalData.group00 entry00 := by
  apply StateTable.correct_of_window_values _ _ _ rfl rfl (by decide +kernel)
  intro w hw
  simp only [IntegerTables.table00,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact StateWindow.values_of_packed checked00_00
  · exact StateWindow.values_of_packed checked00_04
#print axioms local_correct00

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
