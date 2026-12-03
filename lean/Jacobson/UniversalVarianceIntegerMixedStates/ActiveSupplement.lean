import Jacobson.CertificateRootedStateTableTransport
import Jacobson.CertificateActiveStateSound
import Jacobson.CertificateUniversalVarianceCandidateMixedGramData
import Jacobson.UniversalVarianceIntegerTables.Tables
import Jacobson.UniversalVarianceIntegerMixedStates.ActiveCore
import Jacobson.UniversalVarianceIntegerMixedStates.Active06_00
import Jacobson.UniversalVarianceIntegerMixedStates.Active09_00

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates.ActiveSupplement
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private theorem activeShape06 : NumericalData.group06.Shape := by
  intro f hf
  have h : NumericalData.group06.families.all (fun o =>
    decide (o.1.layout = NumericalData.group06.layout ∧ o.1.rootMask = NumericalData.group06.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
private theorem activeLocal06 : IntegerTables.table06.Correct NumericalData.group06 entry06 := by
  have zero : ∀ i ∈ NumericalData.group06.families.map Prod.snd, ([6,56] : List Nat).contains i = false →
      entry06 i = fun _ _ => 0 := by
    intro i hi off
    simp only [NumericalData.group06, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
  apply StateTable.correct_of_window_values _ _ _ rfl rfl (by decide +kernel)
  intro w hw
  simp only [IntegerTables.table06, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ActiveState.values zero active_06_00
  · exact ActiveState.values zero active_06_02
  · exact ActiveState.values zero active_06_04
  · exact ActiveState.values zero active_06_06
  · exact ActiveState.values zero active_06_08
  · exact ActiveState.values zero active_06_10
  · exact ActiveState.values zero active_06_12
  · exact ActiveState.values zero active_06_14

private theorem activeCorrect06 : IntegerTables.table06.Correct NumericalData.group06 CandidateMixedGramData.entry := by
  apply activeLocal06.congr_entry
  intro i hi
  simp only [NumericalData.group06,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


theorem realized06 : NumericalData.group06.Shape ∧ IntegerTables.table06.Correct NumericalData.group06 CandidateMixedGramData.entry :=
  ⟨activeShape06,activeCorrect06⟩
private theorem activeShape09 : NumericalData.group09.Shape := by
  intro f hf
  have h : NumericalData.group09.families.all (fun o =>
    decide (o.1.layout = NumericalData.group09.layout ∧ o.1.rootMask = NumericalData.group09.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
private theorem activeLocal09 : IntegerTables.table09.Correct NumericalData.group09 entry09 := by
  have zero : ∀ i ∈ NumericalData.group09.families.map Prod.snd, ([9,74,75,79,80] : List Nat).contains i = false →
      entry09 i = fun _ _ => 0 := by
    intro i hi off
    simp only [NumericalData.group09, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
  apply StateTable.correct_of_window_values _ _ _ rfl rfl (by decide +kernel)
  intro w hw
  simp only [IntegerTables.table09, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ActiveState.values zero active_09_00
  · exact ActiveState.values zero active_09_02
  · exact ActiveState.values zero active_09_04
  · exact ActiveState.values zero active_09_06
  · exact ActiveState.values zero active_09_08
  · exact ActiveState.values zero active_09_10
  · exact ActiveState.values zero active_09_12
  · exact ActiveState.values zero active_09_14

private theorem activeCorrect09 : IntegerTables.table09.Correct NumericalData.group09 CandidateMixedGramData.entry := by
  apply activeLocal09.congr_entry
  intro i hi
  simp only [NumericalData.group09,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


theorem realized09 : NumericalData.group09.Shape ∧ IntegerTables.table09.Correct NumericalData.group09 CandidateMixedGramData.entry :=
  ⟨activeShape09,activeCorrect09⟩
theorem realized : List.Forall₂ (fun g t => g.Shape ∧ t.Correct g CandidateMixedGramData.entry)
    [NumericalData.group00,NumericalData.group03,NumericalData.group04,NumericalData.group05,NumericalData.group06,NumericalData.group07,NumericalData.group08,NumericalData.group09,NumericalData.group10,NumericalData.group11,NumericalData.group12,NumericalData.group13] [IntegerTables.table00,IntegerTables.table03,IntegerTables.table04,IntegerTables.table05,IntegerTables.table06,IntegerTables.table07,IntegerTables.table08,IntegerTables.table09,IntegerTables.table10,IntegerTables.table11,IntegerTables.table12,IntegerTables.table13] := by
  exact .cons ActiveCore.realized00 (.cons ActiveCore.realized03 (.cons ActiveCore.realized04 (.cons ActiveCore.realized05 (.cons realized06 (.cons ActiveCore.realized07 (.cons ActiveCore.realized08 (.cons realized09 (.cons ActiveCore.realized10 (.cons ActiveCore.realized11 (.cons ActiveCore.realized12 (.cons ActiveCore.realized13 (.nil))))))))))))
#print axioms realized
end Jacobson.Certificate.UniversalVariance.IntegerMixedStates.ActiveSupplement
