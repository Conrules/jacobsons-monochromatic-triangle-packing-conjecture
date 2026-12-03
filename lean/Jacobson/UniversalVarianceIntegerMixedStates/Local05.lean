import Jacobson.CertificateRootedWindowStreamSound
import Jacobson.UniversalVarianceIntegerTables.Tables
import Jacobson.UniversalVarianceIntegerMixedStates.Stream05_00
import Jacobson.UniversalVarianceIntegerMixedStates.Stream05_04

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem shape05 : NumericalData.group05.Shape := by
  intro f hf
  have h : NumericalData.group05.families.all (fun o =>
    decide (o.1.layout = NumericalData.group05.layout ∧ o.1.rootMask = NumericalData.group05.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
theorem local_correct05 : IntegerTables.table05.Correct NumericalData.group05 entry05 := by
  apply StateTable.correct_of_window_values _ _ _ rfl rfl (by decide +kernel)
  intro w hw
  simp only [IntegerTables.table05,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact StateStream.values_correct checked05_00
  · exact StateStream.values_correct checked05_02
  · exact StateStream.values_correct checked05_04
  · exact StateStream.values_correct checked05_06
  · exact StateStream.values_correct checked05_08
  · exact StateStream.values_correct checked05_10
  · exact StateStream.values_correct checked05_12
  · exact StateStream.values_correct checked05_14
#print axioms local_correct05

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
