import Jacobson.CertificateRootedWindowStreamSound
import Jacobson.UniversalVarianceIntegerTables.Tables
import Jacobson.UniversalVarianceIntegerMixedStates.Stream07_00
import Jacobson.UniversalVarianceIntegerMixedStates.Stream07_04

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem shape07 : NumericalData.group07.Shape := by
  intro f hf
  have h : NumericalData.group07.families.all (fun o =>
    decide (o.1.layout = NumericalData.group07.layout ∧ o.1.rootMask = NumericalData.group07.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
theorem local_correct07 : IntegerTables.table07.Correct NumericalData.group07 entry07 := by
  apply StateTable.correct_of_window_values _ _ _ rfl rfl (by decide +kernel)
  intro w hw
  simp only [IntegerTables.table07,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact StateStream.values_correct checked07_00
  · exact StateStream.values_correct checked07_02
  · exact StateStream.values_correct checked07_04
  · exact StateStream.values_correct checked07_06
  · exact StateStream.values_correct checked07_08
  · exact StateStream.values_correct checked07_10
  · exact StateStream.values_correct checked07_12
  · exact StateStream.values_correct checked07_14
#print axioms local_correct07

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
